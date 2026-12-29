"""OCR tab (user, 2026-11-01): takes a PDF as it is, strips its OCR text layer and reads every
page afresh with Tesseract -- the pages themselves (scans, pictures, JBIG2 text) are never
touched. Made for the Communist International / The Communist issues that came out of the Auto
run well processed but with their old Acrobat Paper Capture or iText text kept: misread words
("verv", "tfiere") and words out of reading order.

Stripping the old layer follows ocr_layer_tool.py (Tools/PDF tools/PDF strip or fix ocr,
2026-10-31): the OCR layer is only the text nobody can see --
  - invisible text (render mode 3 or 7), and
  - visible text a later, page-covering image paints over (older ABBYY "image over text",
    which ghosts through once the scan's white turns transparent).
Visible text drawn on top of the images is the page itself (Acrobat ClearScan lettering, a
born-digital page) and is never touched -- such a page also gets no new OCR, it has its text.

Language, as on the other tabs: typed-in codes, or detected -- "book" (one language, or two
scripts, for the whole book, as the Auto tab does), "page" (each page read in its own
language) or "word" (every language found anywhere in the book given to Tesseract together,
which then picks per word -- for books that mix languages within pages)."""
import os
import re
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import pikepdf
from pikepdf import Name, Operator
from PIL import Image

import process_scanned_pdf as psp

OCR_DPI_MIN, OCR_DPI_MAX = 200, 400   # pages are read at their scan's resolution, within these
LANG_SAMPLE_PAGES = 12                # pages looked at to find the book's language(s)
WORD_MODE_MAX_LANGS = 3               # Tesseract slows and guesses worse with more at once


# ------------------------------------------------- the old layer (from ocr_layer_tool.py)

TEXT_SHOW_OPS = {"Tj", "TJ", "'", '"'}
TEXT_POSITION_OPS = {"Td", "TD", "Tm", "T*"}
TEXT_STATE_OPS = {"Tc", "Tw", "Tz", "TL", "Tf", "Tr", "Ts"}
INVISIBLE_MODES = {3, 7}
COVER_FRACTION = 0.5   # an image this big (of the page area) hides what's under it


def _iter_form_xobjects(resources, seen):
    if resources is None or Name.XObject not in resources:
        return
    for _, xobj in resources.XObject.items():
        if not isinstance(xobj, pikepdf.Stream) or xobj.get(Name.Subtype) != Name.Form:
            continue
        if xobj.objgen in seen:
            continue
        seen.add(xobj.objgen)
        yield xobj
        yield from _iter_form_xobjects(xobj.get(Name.Resources), seen)


def _holders(page, seen):
    """(holder, resources) for a page and its nested form XObjects."""
    res = page.obj.get(Name.Resources)
    yield page, res
    for form in _iter_form_xobjects(res, seen):
        yield form, form.get(Name.Resources)


def _holder_area(holder):
    box = holder.obj.MediaBox if isinstance(holder, pikepdf.Page) else holder.get(Name.BBox)
    if box is None:
        return 0
    x0, y0, x1, y1 = (float(v) for v in box)
    return abs((x1 - x0) * (y1 - y0))


def _concat(m, ctm):
    a, b, c, d, e, f = m
    A, B, C, D, E, F = ctm
    return (a * A + b * C, a * B + b * D, c * A + d * C, c * B + d * D,
            e * A + f * C + E, e * B + f * D + F)


def _covering_image_index(instructions, resources, area):
    """Index of the last image painted over most of the page, or -1."""
    images = set()
    if resources is not None and Name.XObject in resources:
        images = {str(k) for k, x in resources.XObject.items()
                  if isinstance(x, pikepdf.Stream) and x.get(Name.Subtype) == Name.Image}
    ctm, stack, last = (1, 0, 0, 1, 0, 0), [], -1
    for i, (operands, op) in enumerate(instructions):
        name = str(op)
        if name == "q":
            stack.append(ctm)
        elif name == "Q":
            ctm = stack.pop() if stack else ctm
        elif name == "cm":
            ctm = _concat(tuple(float(v) for v in operands), ctm)
        elif name == "Do" and str(operands[0]) in images:
            a, b, c, d = ctm[:4]
            if area and abs(a * d - b * c) >= COVER_FRACTION * area:
                last = i
    return last


def _classify_text(instructions, cover_idx):
    """Index of every text-showing operator -> 'invisible', 'covered' or 'visible'."""
    kinds, tr, stack, bt = {}, 0, [], -1
    for i, (operands, op) in enumerate(instructions):
        name = str(op)
        if name == "q":
            stack.append(tr)
        elif name == "Q":
            tr = stack.pop() if stack else tr
        elif name == "Tr":
            try:
                tr = int(operands[0])
            except Exception:
                tr = 0
        elif name == "BT":
            bt = i
        elif name in TEXT_SHOW_OPS:
            kinds[i] = "invisible" if tr in INVISIBLE_MODES else "covered" if bt < cover_idx else "visible"
    return kinds


def _strip_text(instructions, kinds):
    """The content stream without its hidden (OCR) text; visible text stays."""
    keep_any = "visible" in kinds.values()
    out, block, shown = [], None, False
    for i, (operands, op) in enumerate(instructions):
        name = str(op)
        if name == "BT":
            block, shown = [], False
            continue
        if block is None:
            out.append((operands, op))
            continue
        if name == "ET":
            if shown:
                out.append(([], Operator("BT")))
                out.extend(block)
                out.append((operands, op))
            else:
                # nothing left to show: drop the text object but keep the state it sets
                # (colour, marked content, and text state later text may inherit)
                out.extend((o, p) for o, p in block
                           if str(p) not in TEXT_POSITION_OPS
                           and (keep_any or str(p) not in TEXT_STATE_OPS))
            block = None
            continue
        if name in TEXT_SHOW_OPS:
            if kinds.get(i) != "visible":
                continue
            shown = True
        block.append((operands, op))
    cleaned = []   # marked-content wrappers left empty
    for operands, op in out:
        if str(op) == "EMC" and cleaned and str(cleaned[-1][1]) in ("BDC", "BMC"):
            cleaned.pop()
            continue
        cleaned.append((operands, op))
    return cleaned


def strip_ocr_layer(pdf):
    """Removes the OCR text from every page and form XObject of an open pikepdf PDF.
    Returns (pages that had OCR text, set of page indices with visible text)."""
    stripped, visible, seen = 0, set(), set()
    for n, page in enumerate(pdf.pages):
        had = False
        for holder, res in _holders(page, seen):
            instr = pikepdf.parse_content_stream(holder)
            kinds = _classify_text(instr, _covering_image_index(instr, res, _holder_area(holder)))
            keep_text = "visible" in kinds.values()
            if keep_text:
                visible.add(n)
            if all(k == "visible" for k in kinds.values()):
                continue    # no OCR text here
            had = True
            data = pikepdf.unparse_content_stream(_strip_text(instr, kinds))
            if isinstance(holder, pikepdf.Page):
                holder.obj.Contents = pdf.make_stream(data)
                d = holder.obj
            else:
                holder.write(data)
                d = holder
            if not keep_text:
                if res is not None and Name.Font in res:
                    del res[Name.Font]
                if Name.StructParents in d:
                    del d[Name.StructParents]
        stripped += had
    if not visible:
        # the tag structure only described the old OCR text
        for key in (Name.StructTreeRoot, Name.MarkInfo):
            if key in pdf.Root:
                del pdf.Root[key]
        for page in pdf.pages:
            for key in (Name.StructParents, Name.Tabs):
                if key in page.obj:
                    del page.obj[key]
    return stripped, visible


# ------------------------------------------------------------------- language

# Tesseract's script detector guesses on sparse pages: the Communist International's 1939
# contents list (English) came out "Cyrillic" on 12 of 13 pages at 200 dpi, all with a
# confidence under 1.3 -- at 300 dpi 10 of 13 were Latin, the 3 Cyrillic ones under 0.6.
OSD_MIN_CONFIDENCE = psp.OSD_MIN_CONFIDENCE
DETECT_DPI_MIN = 300


_page_script = psp._page_script
_script_language = psp._script_language


def page_language(grey, fallback):
    """Tesseract language code for one page's grey pixels (see psp.page_language)."""
    return psp.page_language(Image.fromarray(grey), fallback)


def _render(page, dpi):
    import fitz
    pix = page.get_pixmap(dpi=dpi, colorspace=fitz.csGRAY, alpha=False)
    return np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width).copy()


def _page_dpi(page):
    """The page's scan resolution (its largest image), within OCR_DPI_MIN..OCR_DPI_MAX."""
    infos = page.get_image_info()
    if not infos:
        return 300
    big = max(infos, key=lambda d: d["width"] * d["height"])
    bw_pt = max(1e-6, big["bbox"][2] - big["bbox"][0])
    return int(round(min(OCR_DPI_MAX, max(OCR_DPI_MIN, big["width"] / bw_pt * 72.0))))


def _sample(indices, k):
    if len(indices) <= k:
        return list(indices)
    return [indices[int(i * (len(indices) - 1) / (k - 1))] for i in range(k)]


def book_languages(doc, pages, scope, log):
    """'+'-joined language codes for the whole book, from sampled pages with text whose
    script is told with confidence (all of them when none is). "book": the main language,
    plus the language of a second script on a real share of the pages (as the Auto tab's
    psp.detect_book_language); "word": every language found (Tesseract chooses per word)."""
    seen = []   # (script, confidence, image)
    for i in _sample(pages, LANG_SAMPLE_PAGES):
        g = _render(doc[i], max(DETECT_DPI_MIN, _page_dpi(doc[i])))
        if float((g < 128).mean()) > 0.02:
            img = Image.fromarray(g)
            script, conf = _page_script(img)
            if script in psp._SCRIPT_LANGS:
                seen.append((script, conf, img))
    if not seen:
        log('  (couldn\'t tell the language of the text -- using "eng")')
        return psp.with_latin_accents("eng")
    sure = [s for s in seen if s[1] >= OSD_MIN_CONFIDENCE] or seen
    langs = {}   # language -> (pages, script)
    for script, _conf, img in sure:
        lang = _script_language(img, script)
        langs[lang] = (langs.get(lang, (0, script))[0] + 1, script)
    ranked = sorted(langs.items(), key=lambda kv: -kv[1][0])
    found = ", ".join(f"{l} on {n}" for l, (n, _s) in ranked)
    if scope == "word":
        # a further language needs two pages: one page of a German Fraktur issue read as Arabic
        # (Communist International 1919, a damaged scan) would have made all of it "deu_latf+ara"
        keep = [l for k, (l, (n, _s)) in enumerate(ranked) if k == 0 or n >= 2]
        result = psp.with_latin_accents("+".join(keep[:WORD_MODE_MAX_LANGS]))
        log(f"  OCR languages found: \"{result}\" ({found} of {len(sure)} page(s) told with confidence, "
            f"{len(seen)} sampled) -- Tesseract chooses among them word by word")
        return result
    main, (_n, main_script) = ranked[0]
    chosen = [main]
    for lang, (n, script) in ranked[1:]:
        if script != main_script and n >= 2 and n >= 0.25 * len(sure) and \
                all(langs[c][1] != script for c in chosen):
            chosen.append(lang)
    result = psp.with_latin_accents("+".join(chosen))
    log(f"  OCR language detected: \"{result}\" ({found} of {len(sure)} page(s) told with confidence, "
        f"{len(seen)} sampled)")
    return result


# ----------------------------------------------------------------- new layer

def _rotation_cm(rot, mbox):
    """Matrix taking the upright (as displayed) page, as Tesseract read it, into the
    page's own coordinates (its /Rotate undone, its MediaBox origin added)."""
    x0, y0, x1, y1 = (float(v) for v in mbox)
    w, h = x1 - x0, y1 - y0
    return {0: (1, 0, 0, 1, x0, y0),
            90: (0, 1, -1, 0, x0 + w, y0),
            180: (-1, 0, 0, -1, x0 + w, y0 + h),
            270: (0, -1, 1, 0, x0, y0 + h)}[rot % 360]


def _add_ocr_layer(pdf, page, layer):
    """Draws a compute_ocr_text_object() layer on the page, after (on top of) its content,
    in a q..Q of its own so nothing the page left in its graphics state moves it."""
    form, _draw = psp._make_ocr_form_xobject(pdf, layer, 0, 0)
    name = page.add_resource(form, Name.XObject, prefix="XOcr")
    rot = int(page.obj.get(Name.Rotate, 0)) % 360
    cm = " ".join(f"{v:.4f}" if isinstance(v, float) else str(v) for v in _rotation_cm(rot, page.mediabox))
    page.contents_add(pdf.make_stream(b"q\n"), prepend=True)
    page.contents_add(pdf.make_stream(f"\nQ\nq {cm} cm {name} Do Q\n".encode()))


def _same_pictures(a_path, b_path, n, log, pages=6):
    """True when both files render the same on up to `pages` evenly spread pages: stripping
    and adding invisible text must not change a single pixel."""
    import fitz
    with fitz.open(a_path) as a, fitz.open(b_path) as b:
        if len(a) != len(b):
            log(f"    ! self-check: page count changed ({len(a)} -> {len(b)})")
            return False
        for i in sorted({int(k * (n - 1) / max(1, pages - 1)) for k in range(min(pages, n))}):
            if a[i].get_pixmap(dpi=50).samples != b[i].get_pixmap(dpi=50).samples:
                log(f"    ! self-check: page {i + 1} looks different")
                return False
    return True


def ocr_output_path(input_path):
    """"x.pdf" or "x_processed.pdf" -> "x_ocr.pdf", beside it."""
    root = os.path.splitext(os.path.abspath(input_path))[0]
    root = re.sub(r"_processed$", "", root, flags=re.IGNORECASE)
    return root + "_ocr.pdf"


def redo_ocr_pdf(input_pdf, output_pdf, ocr_lang="auto", lang_scope="book", redo="always",
                 workers=4, quiet=False, job_control=None, lang_choices="", **_ignored):
    """Writes `output_pdf`: `input_pdf` with its OCR text layer replaced by a fresh one.
    redo="check": only when the old layer fails existing_ocr_is_good (as in the Auto tab);
    a good one is left alone and nothing is written."""
    import fitz

    def log(msg):
        if not quiet:
            print(msg)

    def check():
        if job_control is not None:
            job_control.check()

    t0 = time.time()
    before = os.path.getsize(input_pdf)
    print(f"\nRedo OCR: {os.path.basename(input_pdf)} ({before / 1e6:.1f} MB)...")
    os.environ.setdefault("OMP_THREAD_LIMIT", "1")   # pages run side by side instead
    psp.require_ocr_languages("osd", log)            # also locates Tesseract in this process
    doc = fitz.open(input_pdf)
    try:
        n = len(doc)
        for page in doc:   # read the whole sheet the text is placed on
            mb, cb = page.mediabox, page.cropbox
            if abs(mb.width - cb.width) > 0.5 or abs(mb.height - cb.height) > 0.5:
                # (only then: MuPDF refuses even an equal CropBox when the MediaBox starts a hair
                # below zero, as on the Communist International's [0 -0.12 615 829])
                page.set_cropbox(mb)
        pages = list(range(n))
        body = pages[2:-2] if n > 8 else pages
        auto = ocr_lang == "auto"
        choices = psp.require_ocr_languages(lang_choices, log) if auto and lang_choices else ""
        if choices and lang_scope != "book":
            lang = choices      # per word: Tesseract chooses among them; per page: the fallback
        elif choices:
            found = [c for c in book_languages(doc, body, "book", log).split("+") if c in choices.split("+")]
            lang = psp.with_latin_accents("+".join(found) or choices.split("+")[0])
        else:
            lang = book_languages(doc, body, lang_scope, log) if auto else ocr_lang
        lang = psp.require_ocr_languages(lang, log)
        check()
        if redo == "check":
            if psp.existing_ocr_is_good(input_pdf, pages, lang.split("+")[0], log):
                log("  the old text layer is good -- left as it is, nothing written")
                return
        per_page = auto and lang_scope == "page"
        if per_page and choices:
            log(f"  each page is read in its own language, chosen from \"{choices}\"")
        elif per_page:
            log(f"  each page is read in its own language (\"{lang}\" where a page doesn't tell)")
        else:
            log(f"  reading the pages in \"{lang}\"")

        with pikepdf.open(input_pdf) as pdf:
            stripped, visible = strip_ocr_layer(pdf)
            log(f"  old OCR text removed from {stripped} of {n} page(s)")
            if visible:
                log(f"  {len(visible)} page(s) carry visible text (the page itself, e.g. ClearScan) -- "
                    "left as they are, no new OCR there")
            ready, used = set(lang.split("+")), {}

            def read(i):
                g = _render(doc[i], dpi[i])
                page_lang = lang
                if per_page and choices:
                    page_lang = psp.with_latin_accents(psp.page_language_among(Image.fromarray(g), choices) or choices)
                elif per_page:
                    page_lang = page_language(g, lang)
                    if page_lang not in ready:
                        page_lang = psp.require_ocr_languages(page_lang, log)
                        ready.add(page_lang)
                used[page_lang] = used.get(page_lang, 0) + 1
                return g, page_lang

            todo = [i for i in pages if i not in visible]
            dpi = {i: _page_dpi(doc[i]) for i in todo}
            ex = ThreadPoolExecutor(max_workers=max(1, workers))
            futures, written, ahead = {}, 0, max(2, 2 * workers)
            try:
                k = 0
                for pos, i in enumerate(todo):
                    while k < len(todo) and k < pos + ahead:   # rendering stays a few pages ahead
                        j = todo[k]
                        g, page_lang = read(j)
                        futures[j] = ex.submit(psp.ocr_page_pdf, Image.fromarray(g), page_lang, dpi[j])
                        k += 1
                    check()
                    try:
                        pdf_bytes = futures.pop(i).result()
                    except Exception as e:
                        log(f"    ! OCR failed on page {i + 1} ({e}) -- no text layer for it")
                        continue
                    # the page was read above; its pixels are only checked for being there
                    layer = psp.compute_ocr_text_object(np.zeros((1, 1), np.uint8), dpi[i], lang, pdf,
                                                        log, prefetched=_Done(pdf_bytes))
                    if layer is not None:
                        _add_ocr_layer(pdf, pdf.pages[i], layer)
                        written += 1
                    if not quiet:   # one live line, updated in place (and the queue's progress bar)
                        print(f"{psp.CONSOLE_ONLY_PREFIX}OCR: page {pos + 1}/{len(todo)}...")
            finally:
                ex.shutdown(wait=False, cancel_futures=True)
            if per_page:
                log("  languages used: " + ", ".join(f"{l} on {c}" for l, c in used.items()) + " page(s)")
            log(f"  new OCR text on {written} of {len(todo)} page(s)")
            check()
            tmp = output_pdf + ".tmp"
            # No remove_unreferenced_resources(): the old fonts are already unlinked (and so not
            # saved), and on the Communist International 1920 issues it changed how 37 of 40
            # pages render (by one grey level, but the self-check below wants them identical).
            pdf.save(tmp, compress_streams=True, object_stream_mode=pikepdf.ObjectStreamMode.generate)
    finally:
        doc.close()
    try:
        if not _same_pictures(input_pdf, tmp, n, log):
            log("  !! the pages don't look the same as in the original -- discarded, nothing written")
            raise RuntimeError("self-check failed: the pages changed")
        os.replace(tmp, output_pdf)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    after = os.path.getsize(output_pdf)
    log(f"  {before / 1e6:.1f} MB -> {after / 1e6:.1f} MB, pages unchanged, in {time.time() - t0:.0f}s")
    print(f"\nOutput file (full path): {os.path.abspath(output_pdf)}")


class _Done:
    """A finished result in the shape compute_ocr_text_object's `prefetched` expects."""
    def __init__(self, value):
        self.value = value

    def result(self):
        return self.value
