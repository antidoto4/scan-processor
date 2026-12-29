#!/usr/bin/env python3
"""
book_classifier.py -- decides how the Auto tab should process a book.

For each book (a PDF, or a folder of page images):

  vector            the pages are drawn as text in fonts (born-digital, or
                    Acrobat ClearScan) -> lossless optimize only
  already_optimal   a scanned PDF whose pages are already 1-bit JBIG2 (e.g.
                    this app's own output) -> leave alone / lossless optimize
  ocr_only          a clean hybrid scan that is already in this app's layout (a 1-bit
                    JBIG2 text stencil over its pictures) -> pages left exactly as they
                    are, only the OCR text layer is checked / redone (user, 2026-11-13)
  mono              scanned, no picture needs grey or colour -> mono pipeline
  hybrid            scanned, some pictures need grey or colour -> hybrid
                    pipeline (greyscale unless real colour was found), as a
                    "clean" or "messy" scan (see scan_is_messy)

Scanned books are judged from a sample of pages run through the same
picture detection the hybrid pipeline uses; every detected region is then
measured:

  * debris    -- uniform dark blocks, or dark bands along the page edge
                 (scanner bed, hands, uncropped open-face scans)
  * line art  -- pure ink-and-paper (woodcuts, engravings in solid black):
                 JBIG2 at full resolution keeps it perfectly, so it doesn't
                 need grey
  * grey      -- a halftone dot screen or real in-between tones
  * colour    -- colour that remains AFTER removing the paper's own tint, so
                 yellowed paper alone never counts as colour

Mistakes aren't symmetric: hybrid on a text-only page gives exactly mono's
result, while mono flattens real photos. So unclear cases lean hybrid and
are flagged for a look; every book also gets a review sheet (sample pages
with the regions outlined) so a wrong call is visible at a glance.
"""
import os
import time
import tempfile
import multiprocessing

# One maths thread per process, set before numpy loads (see the same lines in
# process_scanned_pdf.py: otherwise ~1 GB is reserved per process).
for _var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_var, "1")

import numpy as np
import cv2
import pikepdf
from PIL import Image

import process_scanned_pdf as psp

Image.MAX_IMAGE_PIXELS = None

SAMPLE_PAGES = 16
MIN_REGION_FRAC = 0.01          # regions smaller than 1% of the page are ignored
STALL_SECONDS = 900             # give up on a book when no sample page finishes for this long
COLOR_CHROMA = 15.0             # 95th-percentile Lab chroma after paper white-balance
CLASSIFY_DPI = 200              # pages are analyzed at this resolution: fast, and halftone dots blur
                                # into the real grey tones they stand for
TEXT_INK_FRAC = 0.6             # a region whose ink is mostly letter-sized marks is text, not a picture
SHADOW_DETAIL = 18.0            # mean |Laplacian| below this + touching the edge = a soft shadow


class Cancelled(Exception):
    pass


# ---------------------------------------------------------------------------
# PDF structure (instant)
# ---------------------------------------------------------------------------

def counts_scan(kinds):
    return kinds.count("scan")


def _has_jbig2_stencil(doc, page, big):
    """True when the page's text is already a 1-bit JBIG2 stencil: a JBIG2 image mask drawn on
    the page (this app's own /XText), or a page image whose /Mask is a JBIG2 image mask (the
    mask + background layout of Internet Archive / Acrobat MRC scans)."""
    def jb2(x):
        return doc.xref_get_key(x, "Filter")[1] == "/JBIG2Decode"
    try:
        for t in page.get_images(full=True):
            x = t[0]
            if jb2(x) and doc.xref_get_key(x, "ImageMask")[1] == "true":
                return True
        for info in big:
            x = info.get("xref") or 0
            k, v = doc.xref_get_key(x, "Mask") if x else ("null", "")
            if k == "xref" and jb2(int(v.split()[0])):
                return True
    except Exception:
        pass
    return False


JBIG2_SAMPLE_PAGES = 8
JBIG2_GAIN_TO_REDO = 0.90      # re-encode only when our own encoding of the same pages comes out below 90% of theirs


def jbig2_input_is_decent(path, log=print):
    """(decent, why). The input's pages are already 1-bit JBIG2 (plain page images). Re-encoding is
    worth it only if it makes the file smaller: a sample of its pages is encoded here with this app's
    letter matching (Auto threshold, 0.85 for normal print; a LOWER number matches letters more
    liberally and gives a SMALLER file) and the sample's bytes are compared with the same pages'
    bytes in the input. The sample is encoded with its own symbol dictionary, which is dearer per
    page than a whole book's shared one, so the test leans toward keeping the input (user, 2026-12-04:
    never re-compress to make a file bigger; Shlonsky 5.8 MB in, 6.4 MB out)."""
    import fitz, tempfile
    import process_scanned_pdf as psp
    doc = fitz.open(path)
    n = len(doc)
    idx = sorted({int(i * (n - 1) / max(1, JBIG2_SAMPLE_PAGES - 1)) for i in range(min(n, JBIG2_SAMPLE_PAGES))})
    arrays, theirs, glob_seen = [], 0, {}
    for i in idx:
        page = doc[i]
        info = [t for t in psp.drawn_image_info(page)
                if (t["bbox"][2] - t["bbox"][0]) * (t["bbox"][3] - t["bbox"][1]) >= 0.7 * page.rect.width * page.rect.height]
        if len(info) != 1:
            continue
        x = info[0].get("xref") or 0
        raw = doc.xref_stream_raw(x)
        theirs += len(raw)
        dp = doc.xref_get_key(x, "DecodeParms")[1]
        if "JBIG2Globals" in dp:
            try:
                gx = int(dp.split("JBIG2Globals")[1].split()[0])
                glob_seen[gx] = len(doc.xref_stream_raw(gx))
            except Exception:
                pass
        pm = fitz.Pixmap(doc, x)
        if pm.colorspace is not None and pm.n > 1:
            pm = fitz.Pixmap(fitz.csGRAY, pm)
        g = np.frombuffer(pm.samples, np.uint8).reshape(pm.height, pm.width)
        arrays.append(g > 127)                                  # True = white
    if len(arrays) < 6:
        return False, "too few pages to judge"
    # the input's dictionary(ies) belong to the whole book: charge the sample its share
    theirs += sum(glob_seen.values()) * len(arrays) / max(1, n)
    enc = psp.require_jbig2_encoder()
    prev = os.environ.get(psp.JBIG2_THRESHOLD_ENV)
    os.environ[psp.JBIG2_THRESHOLD_ENV] = "auto"
    try:
        with tempfile.TemporaryDirectory() as tmp:
            res = psp.encode_text_batch(arrays, [f"s{i}" for i in range(len(arrays))], tmp, enc, log=lambda *a: None)
    finally:
        if prev is None:
            os.environ.pop(psp.JBIG2_THRESHOLD_ENV, None)
        else:
            os.environ[psp.JBIG2_THRESHOLD_ENV] = prev
    ours = sum(len(r[0]) for r in res) + (len(res[0][1]) if res and res[0][1] else 0)
    ratio = ours / max(1, theirs)
    if ratio < JBIG2_GAIN_TO_REDO:
        return False, (f"the input's JBIG2 is loose: this app's matching codes the same {len(arrays)} pages in "
                       f"{ratio:.0%} of its bytes -> re-encoded")
    return True, (f"the input is already 1-bit JBIG2 and this app's matching would not make it smaller "
                  f"({ratio:.0%} of its bytes on {len(arrays)} sampled pages) -> pages left untouched, OCR only")


def pdf_structure(path, max_pages=40):
    """Per-page look at what a PDF draws: full-page images vs visible text."""
    import fitz
    doc = fitz.open(path)
    n = len(doc)
    # Spread over the whole book also when it has fewer pages than max_pages
    # (a 6-page article was judged on its publisher's cover page alone: Eley, 2026-10-21)
    k = min(n, max_pages)
    idx = sorted({int(i * (n - 1) / max(1, k - 1)) for i in range(k)})
    kinds = []
    jbig2_only = True
    jb2_pages = 0              # pages whose image is JBIG2, shared symbol dictionary or not
    bilevel_only = True
    with_ocr = 0
    stencil_pages = 0
    for i in idx:
        page = doc[i]
        area = page.rect.width * page.rect.height or 1
        big = []
        for info in psp.drawn_image_info(page):
            b = info["bbox"]
            cover = max(0.0, (b[2] - b[0]) * (b[3] - b[1])) / area
            if cover >= 0.7:
                big.append(info)
        try:
            visible, total = psp.seen_text_chars(page)     # an OCR layer, however hidden, is not seen
            hidden = total - visible
        except Exception:
            visible, hidden = len(page.get_text().strip()), 0
        # A page scan with an OCR layer may also carry a little visible text: a
        # download stamp in the margin ("This content downloaded from ... on
        # ...", JSTOR, ~120 chars over ~2500 hidden). Its OCR layer is what
        # counts -- such a page is a scan whose (often poor) OCR gets redone,
        # not born-digital text kept as is (Agursky, Baier, Carlton, 2026-10-20).
        stamped_scan = big and hidden >= 50 and hidden > 3 * visible
        if visible >= 50 and not stamped_scan:
            # Text drawn in fonts -- even over a full-page background image
            # (Adobe ClearScan keeps a faded page image under its font text).
            kinds.append("vector")
        elif big:
            kinds.append("scan")
            with_ocr += hidden >= 50
            stencil_pages += _has_jbig2_stencil(doc, page, big)
            page_not_jb2 = False
            for info in big:
                if info.get("bpc") != 1:
                    bilevel_only = False
                x = info.get("xref") or 0
                if not x or doc.xref_get_key(x, "Filter")[1].strip("[] ") != "/JBIG2Decode":   # a lone filter, written bare or in an array
                    jbig2_only = False
                    page_not_jb2 = True
                elif "JBIG2Globals" not in doc.xref_get_key(x, "DecodeParms")[1]:
                    # per-page JBIG2 without a shared symbol dictionary (Acrobat
                    # Paper Capture) re-encodes to about half the size -- not done
                    # yet (Wistrich, Jews of Vienna: 58 MB, 2026-10-14)
                    jbig2_only = False
            jb2_pages += not page_not_jb2
        else:
            kinds.append("blank")
    counts = {k: kinds.count(k) for k in ("scan", "vector", "blank")}
    content = max(1, counts["scan"] + counts["vector"])
    if counts["vector"] / content >= 0.8:
        kind = "vector"
    elif counts["scan"] / content >= 0.7:
        # Already-JBIG2 pages count as done only with a searchable text layer
        # (this app's own output); without one the book still needs OCR,
        # splitting, cropping and straightening (Keegan: JBIG2 two-page
        # spreads, no text -- left untouched, 2026-10-06).
        kind = "already_optimal" if jbig2_only and with_ocr >= 0.7 * max(1, counts_scan(kinds)) else "scan"
    else:
        kind = "mixed"
    # (>= 90% so that a colour cover or a plate page doesn't spoil it)
    stencil_ready = counts["scan"] > 0 and stencil_pages >= 0.9 * counts["scan"]
    return {"pages": n, "kind": kind, "counts": counts, "bilevel_only": bilevel_only and counts["scan"] > 0,
            "stencil_ready": stencil_ready, "stencil_pages": stencil_pages,
            "jbig2_any": counts["scan"] > 0 and jb2_pages >= 0.9 * counts["scan"]}   # a colour cover may differ


def vector_saving_estimate(path):
    """Bytes a lossless optimize would save: duplicated ToUnicode tables
    (the ClearScan case) -- other gains come from recompression."""
    import hashlib
    pdf = pikepdf.open(path)
    seen, dup = set(), 0
    for page in pdf.pages:
        for _n, font in (page.Resources.get("/Font") or {}).items():
            tu = font.get("/ToUnicode")
            if tu is None or tu.objgen in seen:
                continue
            seen.add(tu.objgen)
    hashes = {}
    for og in seen:
        o = pdf.get_object(og)
        h = hashlib.md5(o.read_bytes()).hexdigest()
        n = len(o.read_raw_bytes())
        if h in hashes:
            dup += n
        hashes[h] = True
    return dup


# ---------------------------------------------------------------------------
# Sample pages of a scanned book (worker processes)
# ---------------------------------------------------------------------------

def _load_page(kind, path, ref):
    if kind == "image_dir":
        rgb, dpi, _w, _h = psp.load_image_frame(Image.open(ref))
        rgb, _ = psp.crop_to_page_against_dark_surround(rgb, lambda *a: None)
        return rgb, dpi
    import fitz
    page = fitz.open(path)[ref]
    dpi = 300
    infos = page.get_image_info()
    if infos:
        big = max(infos, key=lambda i: i["width"] * i["height"])
        bw = big["bbox"][2] - big["bbox"][0]
        if bw > 0:
            dpi = big["width"] / (bw / 72.0)
    dpi = int(max(72, min(CLASSIFY_DPI, dpi)))
    pix = page.get_pixmap(dpi=dpi)
    rgb = np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width, pix.n)[:, :, :3].copy()
    return rgb, dpi


_text_ink_fraction = psp.text_ink_fraction   # same test as the real run's picture detector


def _region_features(rgb, box, paper_rgb, glyph_px):
    x0, y0, x1, y1 = box
    h, w = rgb.shape[:2]
    reg = rgb[y0:y1, x0:x1]
    if reg.size == 0:
        return None
    balanced = np.clip(reg.astype(np.float32) / np.maximum(paper_rgb, 1)[None, None, :], 0, 1)
    lab = cv2.cvtColor(balanced, cv2.COLOR_RGB2Lab)
    L = lab[:, :, 0] / 100.0
    chroma = np.hypot(lab[:, :, 1], lab[:, :, 2])
    mid = (L > 0.2) & (L < 0.9)
    chroma_p95 = float(np.percentile(chroma[mid], 95)) if mid.sum() > 50 else 0.0
    ink, paper = (L < 0.35).mean(), (L > 0.8).mean()
    text_frac = _text_ink_fraction(cv2.cvtColor(reg, cv2.COLOR_RGB2GRAY), glyph_px)
    edge = 0.02
    touches = x0 <= w * edge or y0 <= h * edge or x1 >= w * (1 - edge) or y1 >= h * (1 - edge)
    area = (x1 - x0) * (y1 - y0) / float(w * h)
    mean_l, std_l = float(L.mean()), float(L.std())
    detail = float(np.abs(cv2.Laplacian(cv2.cvtColor(reg, cv2.COLOR_RGB2GRAY).astype(np.float32), cv2.CV_32F)).mean())
    # Soft shadow along the page edge (curled pages / spine of an open-face
    # scan): smooth, with almost no detail. Measured at 200 dpi: Bringhurst's
    # edge shadows 13-16, real pictures touching an edge 32-61 (Tarot, Booth).
    edge_shadow = touches and detail < SHADOW_DETAIL
    rw, rh = x1 - x0, y1 - y0
    # a tall, narrow strip (< 6% of the page wide/high, 5x longer than wide) is
    # a gutter shadow or page-edge band of an open-face scan, not a picture
    # (Bringhurst: the spine's shadow between two photographed pages)
    strip = (max(rw, rh) >= 5 * max(1, min(rw, rh)) and
             (rw < 0.06 * w if rh >= rw else rh < 0.06 * h))
    if (std_l < 0.06 and mean_l < 0.5) or (touches and mean_l < 0.35 and std_l < 0.12) or strip or edge_shadow:
        cls = "debris"
    elif text_frac >= TEXT_INK_FRAC:
        cls = "text"
    elif chroma_p95 >= COLOR_CHROMA:
        # before the ink-or-paper test: flat, light comic colours read as
        # "paper" there (Calvin and Hobbes Sunday page)
        cls = "colour"
    elif ink + paper >= 0.85:
        cls = "lineart"
    else:
        cls = "grey"
    return {"box": [int(v) for v in box], "area": round(area, 4), "class": cls, "chroma": round(chroma_p95, 1),
            "bimodal": round(float(ink + paper), 3), "text": round(text_frac, 2), "detail": round(detail, 1),
            "mean": round(mean_l, 2), "std": round(std_l, 3), "touches_edge": bool(touches)}


TWO_PAGE_MARKS = 60      # letter-sized marks on a side that make it a page of text


def _two_page_evidence(gray):
    """Does this wide image hold two pages side by side? True: a gutter shadow, or text on both
    sides of a blank strip near the middle. False: text with no such gap (one wide page).
    None: nothing to judge by (a picture, a blank page, text on one side only)."""
    h, w = gray.shape
    if w < h * psp.SPREAD_ASPECT:
        return None
    g = cv2.resize(gray, (psp.SPINE_WORK_WIDTH, max(1, int(h * psp.SPINE_WORK_WIDTH / w))),
                   interpolation=cv2.INTER_AREA)
    gh, gw = g.shape
    x, how, conf, _corridors = psp.find_spine_x(g)
    if how == "shadow" and conf >= 0.5:
        return True
    bg = cv2.medianBlur(g, 31)
    dark = ((bg.astype(np.int16) - g) > 40).astype(np.uint8)
    _n, _lab, st, cen = cv2.connectedComponentsWithStats(dark, 8)
    letter = (st[1:, cv2.CC_STAT_HEIGHT] < 0.06 * gh) & (st[1:, cv2.CC_STAT_WIDTH] < 0.05 * gw) & \
             (st[1:, cv2.CC_STAT_AREA] >= 4)
    cx = cen[1:, 0][letter]
    cut = (x if x is not None else 0.5) * gw
    left, right = int((cx < cut).sum()), int((cx >= cut).sum())
    if max(left, right) < TWO_PAGE_MARKS:
        return None
    if x is None:
        return False
    return True if min(left, right) >= TWO_PAGE_MARKS else None


def _page_worker(task):
    kind, path, ref, page_no = task
    rgb, dpi = _load_page(kind, path, ref)
    if dpi > CLASSIFY_DPI * 1.1:
        f = CLASSIFY_DPI / float(dpi)
        rgb = cv2.resize(rgb, None, fx=f, fy=f, interpolation=cv2.INTER_AREA)
        dpi = CLASSIFY_DPI
    h, w = rgb.shape[:2]
    with tempfile.TemporaryDirectory() as workdir:
        if psp.is_pure_image_page(rgb):
            boxes = [(0, 0, w, h)]
        else:
            layer = psp.compute_hybrid_layers_from_rgb(rgb, dpi, False, 0.2, 23.0, False, 300, "jpg", 90,
                                                       workdir, f"c{page_no}", lambda *a: None)
            boxes = [tuple(ph["px_bbox"]) for ph in layer.get("photo_layers") or [] if "px_bbox" in ph]
    # paper colour: the bright background outside the detected regions
    mask = np.ones((h, w), bool)
    for x0, y0, x1, y1 in boxes:
        mask[y0:y1, x0:x1] = False
    gray = cv2.cvtColor(rgb, cv2.COLOR_RGB2GRAY)
    sel = mask & (gray >= np.percentile(gray[mask] if mask.any() else gray, 60))
    paper = np.median(rgb[sel], axis=0) if sel.sum() > 100 else np.array([255.0, 255.0, 255.0])
    _t, rough = cv2.threshold(gray, 0, 1, cv2.THRESH_BINARY_INV + cv2.THRESH_OTSU)
    glyph_px = psp.measure_typical_glyph_px(rough.astype(bool))
    regions = []
    for b in boxes:
        if (b[2] - b[0]) * (b[3] - b[1]) < MIN_REGION_FRAC * w * h:
            continue
        feat = _region_features(rgb, b, paper.astype(np.float32), glyph_px)
        if feat:
            regions.append(feat)
    f = 420.0 / h
    thumb = cv2.resize(rgb, (max(1, int(w * f)), 420), interpolation=cv2.INTER_AREA)
    # Text direction (Tesseract), to spot books scanned sideways.
    osd = psp._rotation_worker(("img", ref, 0) if kind == "image_dir" else ("pdf", path, ref, 0))
    two = _two_page_evidence(gray if w >= h else np.ascontiguousarray(np.rot90(gray)))
    return {"page": page_no, "size": (w, h), "dpi": dpi, "paper": [round(float(v)) for v in paper],
            "regions": regions, "thumb": thumb, "scale": f, "osd": osd, "two_pages": two}


# ---------------------------------------------------------------------------
# Clean or messy scan (hybrid books)
# ---------------------------------------------------------------------------
# Clean = every text area of the book is already pure black on white (a scan
# that went through ScanTailor-like processing, or JBIG2 text): only the
# pictures have grey or colour, and the run just improves the PDF. Any grey or
# colour pixels in the text anywhere make the whole book messy (user,
# 2026-10-23; before, Auto took the Hybrid tab's Clean/Messy choice for every
# book). Judged on the scan's own pixels -- a rendered page blurs black-and-
# white letters into grey (our own JBIG2 output measured 4% grey that way).
# Measured (_tools/messy_probe.py): word boxes of pure scans 0% in-between
# pixels; grey scans' letter edges and paper 8-100%.
PURE_BLACK, PURE_WHITE, PURE_CHROMA = 48, 208, 24   # in-between = grey between these, or coloured
PURE_PAGE_SHARE = 0.002         # a page this pure needs no closer look
GREY_WORD_SHARE = 0.03          # a word box with more in-between pixels than this is grey text
MESSY_PAGE_WORDS = 15           # a messy page: at least this many words found...
MESSY_PAGE_GREY = 0.5           # ...and at least this share of them grey (words read in a photo don't count)
PICTURE_PAGE_SHARE = 0.03       # pages with this much photo area (psp.photo_area_share) aren't judged

_purity_docs = {}


def _in_between(rgb):
    g = cv2.cvtColor(rgb, cv2.COLOR_RGB2GRAY)
    spread = rgb.max(axis=2).astype(np.int16) - rgb.min(axis=2)
    return ((g > PURE_BLACK) & (g < PURE_WHITE)) | (spread > PURE_CHROMA)


def _purity_worker(task):
    """(ref, "clean" | "messy" | "unknown", why) for one page."""
    kind, path, ref = task
    try:
        if kind == "image_dir":
            im = Image.open(ref)
            if im.mode == "1":
                return ref, "clean", "black-and-white image"
            rgb = psp.load_image_frame(im)[0]
        else:
            pdf = _purity_docs.get(path)
            if pdf is None:
                pdf = _purity_docs[path] = pikepdf.open(path)
            page = pdf.pages[ref]
            mb = [float(v) for v in page.mediabox]
            area = abs((mb[2] - mb[0]) * (mb[3] - mb[1])) or 1.0
            # Only a continuous-tone image under the text can make it grey: 1-bit
            # images and stencil masks are black and white, small images are pictures
            tone = [o for o in psp.get_image_ops(page)
                    if not bool(o.xobj.get("/ImageMask", False))
                    and int(o.xobj.get("/BitsPerComponent", 8)) != 1
                    and (o.bbox[2] - o.bbox[0]) * (o.bbox[3] - o.bbox[1]) >= 0.5 * area]
            if not tone:
                return ref, "clean", "black-and-white text layer"
            rgb = psp.composite_all_images(page)[0]
            if rgb is None:
                return ref, "clean", "no image"
        between = _in_between(rgb)
        if between.mean() < PURE_PAGE_SHARE:
            return ref, "clean", "pure black and white"
        # A page with a picture isn't judged: lettering inside an engraving, a jacket
        # flap or a photo caption read sideways is the picture's (Place Tarot p114,
        # Eban jacket, CI n13 plate: photo share 0.05-0.77; grey text pages <= 0.006)
        share = _photo_worker(task)[1]
        if share >= PICTURE_PAGE_SHARE:
            return ref, "picture", f"picture on {share:.0%} of the page"
        words = psp._picture_ocr_words(rgb)
        if words is None:
            return ref, "unknown", "no OCR"
        boxes = [between[max(0, y0):y1, max(0, x0):x1] for x0, y0, x1, y1 in words]
        grey = [b.mean() > GREY_WORD_SHARE for b in boxes if b.shape[0] >= 3 and b.shape[1] >= 3]
        if len(grey) >= MESSY_PAGE_WORDS and sum(grey) >= MESSY_PAGE_GREY * len(grey):
            return ref, "messy", f"{sum(grey)} of {len(grey)} words grey"
        return ref, "clean", f"grey only in pictures ({sum(grey)} of {len(grey)} words grey)"
    except Exception as e:
        return ref, "unknown", f"{type(e).__name__}: {e}"


def scan_is_messy(kind, path, refs, page_no, check=lambda: None, on_worker=None, max_workers=None):
    """(messy, reason): pages in a spread order (a sample over the book first, then
    the rest), stopping at the first messy one -- a clean book is read through,
    covers (first and last page) aside. Can't tell -> messy (the safer treatment)."""
    body = refs[1:-1] if len(refs) > 2 else list(refs)
    first = sorted({int(i * (len(body) - 1) / max(1, min(12, len(body)) - 1)) for i in range(min(12, len(body)))})
    order = [body[i] for i in first] + [r for i, r in enumerate(body) if i not in set(first)]
    if not order:
        return True, "no pages to check -> messy"
    workers = max_workers or max(1, min(len(order), os.cpu_count() or 2))
    pool = multiprocessing.get_context("spawn").Pool(processes=workers)
    if on_worker is not None:
        for proc in getattr(pool, "_pool", []):
            on_worker(proc.pid)
    unknown = pictures = 0
    try:
        for ref, verdict, why in pool.imap(_purity_worker, [(kind, path, r) for r in order], chunksize=1):
            check()
            if verdict == "messy":
                return True, f"grey text on page {page_no(ref)} ({why}) -> messy scan"
            unknown += verdict == "unknown"
            pictures += verdict == "picture"
    finally:
        pool.terminate()
        pool.join()
    if unknown:
        return True, f"{unknown} page(s) couldn't be checked -> messy scan"
    if pictures == len(order):
        return True, "every page has a picture, no text page to judge by -> messy scan"
    return False, (f"text pure black on white on all {len(order) - pictures} text pages"
                   + (f" ({pictures} picture pages not judged)" if pictures else "") + " -> clean scan")


# ---------------------------------------------------------------------------
# Book decision
# ---------------------------------------------------------------------------

PHOTO_PAGE_SHARE = 0.15   # psp.photo_area_share from which a page counts as carrying a photograph
PHOTO_BOOK_PAGES = 1      # any photo page makes it a hybrid book: in a mono run nothing keeps a
                          # picture -- Marie, Trotsky: 5 portraits (under the old 3% bar) came out
                          # as outlines or harsh black and white, 2026-10-14


def _photo_worker(task):
    """(ref, photo_area_share, colour?) for one page, from a small preview."""
    kind, path, ref = task
    try:
        if kind == "image_dir":
            im = Image.open(ref)
            im.draft("RGB", (800, 800))
            rgb = np.asarray(im.convert("RGB"))
        else:
            import fitz
            with fitz.open(path) as doc:
                page = doc[ref]
                zoom = 700 / max(1.0, page.rect.width)
                pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), colorspace=fitz.csRGB, alpha=False)
                rgb = np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width, 3).copy()
        share = psp.photo_area_share(rgb)
        if share >= PHOTO_PAGE_SHARE and _photo_region_is_text(kind, path, ref, rgb):
            return ref, 0.0, False
        return ref, share, bool(share >= PHOTO_PAGE_SHARE and psp._is_colour_rgb(rgb))
    except Exception:
        return ref, 0.0, False


def _edge_photo_worker(task):
    """_photo_worker for a page near the book's front or back, counted only when the picture stands on
    white paper (a frontispiece or plate): jackets and endpapers bleed to the edge and are not."""
    kind, path, ref = task
    r, share, colour = _photo_worker(task)
    if share < PHOTO_PAGE_SHARE:
        return r, 0.0, False
    try:
        if kind == "image_dir":
            plate = psp._is_plate_page(("img", ref, 0))
        else:
            plate = psp._is_plate_page(("pdf", path, ref, 0))
    except Exception:
        plate = False
    return (r, share, colour) if plate else (r, 0.0, False)


# A big dark or shaded area is a picture only if no text can be read in it. A shadowed or dirty
# grey scan of plain text (Inprecor: paper darker in the lower half) has the same signature as a
# photograph, but it is full of words, so it must stay in the black-and-white text layer
# (user, 2026-11-22: Comintern Inprecor v03n02 -- 7 of 11 text pages were called photographs).
TEXT_REGION_WORDS = 60       # confidently read words (3+ letters) from which a region is text
TEXT_REGION_COVER = 0.15     # ... or the share of the region the read words cover
TEXT_CHECK_WIDTH = 1700      # px wide the page is rendered for the word count


def _largest_photo_region(rgb):
    """(box, (w, h)) of the largest mid-grey or dark area psp.photo_area_share measures, in the
    coordinates of its working width, or (None, None)."""
    def largest(area):
        h, w = area.shape
        y0, y1, x0, x1 = int(.08 * h), int(.92 * h), int(.08 * w), int(.92 * w)
        a = area[y0:y1, x0:x1]
        n, _lab, st, _c = cv2.connectedComponentsWithStats(a, 8)
        ah, aw = a.shape
        best = (0, None)
        for i in range(1, n):
            x, y, ww, hh, ar = st[i]
            if psp._stack_edge(x, y, ww, hh, aw, ah):
                continue
            if ar > best[0]:
                best = (ar, (x + x0, y + y0, x + x0 + ww, y + y0 + hh))
        return best[0] / float(a.size), best[1], (w, h)
    cands = [largest(psp._grey_areas(rgb)), largest(psp._dark_areas(rgb))]
    s, box, wh = max(cands, key=lambda t: t[0])
    return (box, wh) if box is not None else (None, None)


def _photo_region_is_text(kind, path, ref, rgb_small):
    """True when the page's largest 'picture' area holds readable text (so it is not a picture)."""
    try:
        box, wh = _largest_photo_region(rgb_small)
        if box is None:
            return False
        if kind == "image_dir":
            im = Image.open(ref)
            im.draft("RGB", (TEXT_CHECK_WIDTH, TEXT_CHECK_WIDTH * 2))
            big = np.asarray(im.convert("RGB"))
        else:
            import fitz
            with fitz.open(path) as doc:
                page = doc[ref]
                zoom = TEXT_CHECK_WIDTH / max(1.0, page.rect.width)
                pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), colorspace=fitz.csRGB, alpha=False)
                big = np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width, 3).copy()
        H, W = big.shape[:2]
        sx, sy = W / float(wh[0]), H / float(wh[1])
        x0, y0, x1, y1 = [int(v) for v in (box[0] * sx, box[1] * sy, box[2] * sx, box[3] * sy)]
        crop = cv2.cvtColor(big[y0:y1, x0:x1], cv2.COLOR_RGB2GRAY)
        if crop.size == 0:
            return False
        import pytesseract
        cmd = str(getattr(pytesseract.pytesseract, "tesseract_cmd", "") or "")
        if not os.path.isfile(cmd):
            std = "C:/Program Files/Tesseract-OCR/tesseract.exe"
            if os.path.isfile(std):
                pytesseract.pytesseract.tesseract_cmd = std
        d = pytesseract.image_to_data(crop, lang="eng", config="--psm 6 --dpi 170", output_type=pytesseract.Output.DICT)
        words, cov = 0, 0.0
        for conf, txt, w, h in zip(d["conf"], d["text"], d["width"], d["height"]):
            try:
                ok = float(conf) >= 60 and sum(c.isalpha() for c in str(txt)) >= 3
            except ValueError:
                continue
            if ok:
                words += 1
                cov += int(w) * int(h)
        return words >= TEXT_REGION_WORDS or cov / float(crop.shape[0] * crop.shape[1]) >= TEXT_REGION_COVER
    except Exception:
        return False


def _decide(pages):
    # Scanned sideways? (most readable sample pages have sideways text --
    # the run turns them; see psp.plan_page_rotations)
    readable = [p for p in pages if p.get("osd") and p["osd"][2] >= psp.ROTATE_MIN_CONFIDENCE]
    sideways = len(readable) >= 3 and sum(p["osd"][1] in (90, 270) for p in readable) >= 0.5 * len(readable)

    def upright(p, box=None):
        """Size (and box) as they will be once the page is turned."""
        w, h = p["size"]
        if not sideways:
            return (w, h) if box is None else ((w, h), box)
        if box is None:
            return h, w
        x0, y0, x1, y1 = box
        return (h, w), (y0, x0, y1, x1)

    # Open-face scans: two book pages per image, i.e. clearly wider than tall (once turned)
    # AND, where the pages have anything to judge by, two pages side by side -- a book of
    # landscape format, or of wide tables, is not cut in half.
    spreads = [p for p in pages if upright(p)[0] >= upright(p)[1] * psp.SPREAD_ASPECT]
    judged = [p["two_pages"] for p in spreads if p.get("two_pages") is not None]
    two_pages = sum(judged) >= max(1, 0.5 * len(judged))
    open_face = len(spreads) >= max(1, 0.6 * len(pages)) and two_pages
    if open_face:
        # The fold between the pages -- a full-height strip in the middle of
        # the spread, dotted or grey -- is shadow, not a picture.
        for p in pages:
            for r in p["regions"]:
                (w, h), (x0, y0, x1, y1) = upright(p, r["box"])
                if (r["class"] in ("grey", "colour", "lineart") and y1 - y0 >= 0.85 * h
                        and x1 - x0 <= 0.2 * w and 0.3 * w <= (x0 + x1) / 2 <= 0.7 * w):
                    r["class"] = "debris"
    real = [(p["page"], r) for p in pages for r in p["regions"] if r["class"] in ("grey", "colour")]
    lineart = [(p["page"], r) for p in pages for r in p["regions"] if r["class"] == "lineart"]
    debris = [(p["page"], r) for p in pages for r in p["regions"] if r["class"] == "debris"]
    colour = [r for _p, r in real if r["class"] == "colour"]
    pages_with_real = sorted({p for p, _r in real})
    reasons, flags = [], []
    if real:
        kind = "hybrid"
        grayscale = not colour
        big = max(r["area"] for _p, r in real)
        confident = len(pages_with_real) >= 2 or big >= 0.05
        reasons.append(f"pictures that need grey or colour on {len(pages_with_real)} of {len(pages)} sampled pages")
        reasons.append("real colour found (after removing the paper tint) -> keep colour" if colour else
                       "no real colour (paper tint removed) -> convert pictures to greyscale")
        if not confident:
            flags.append("only one small picture found -- check whether it is real")
    else:
        kind, grayscale, confident = "mono", True, True
        reasons.append("no picture needing grey or colour on any sampled page")
        if lineart:
            reasons.append(f"line art on {len({p for p, _ in lineart})} page(s) -- kept sharp as black and white")
    if sideways:
        reasons.append("scanned sideways -> pages turned upright (pages printed sideways stay as printed)")
    if open_face:
        reasons.append(f"two book pages per image on {len(spreads)} of {len(pages)} sampled pages "
                       f"-> split at the spine")
    if debris:
        reasons.append(f"ignored {len(debris)} dark block(s)/edge band(s) as scanner debris")
        # Judged by how much of the page it covers, not how many pieces: thin
        # gutter strips on every two-page spread (Calvin and Hobbes) are normal.
        # Only DARK debris (black blocks, shadows, hands) signals an open-face
        # or uncropped scan; a light strip of scanner bed beside the page is
        # harmless (Calvin and Hobbes).
        # Expected on open-face scans (surround, hands): splitting and the
        # surround crop deal with it, so no flag there.
        per_page = sum(r["area"] for _p, r in debris if r["mean"] < 0.6) / max(1, len(pages))
        if per_page >= 0.08 and not open_face:
            flags.append(f"scanner debris covers ~{per_page:.0%} of each page (open-face or uncropped scans?) "
                         f"-- check the review sheet")
            confident = False
    return {"kind": kind, "grayscale": grayscale, "confident": confident and not flags,
            "open_face": open_face, "sideways": sideways, "reasons": reasons, "flags": flags}


def review_sheet(pages, decision, label, out_path, per_row=8):
    tiles = []
    for p in pages:
        t = p["thumb"].copy()
        for r in p["regions"]:
            x0, y0, x1, y1 = [int(v * p["scale"]) for v in r["box"]]
            col = {"grey": (0, 170, 0), "colour": (0, 170, 0), "lineart": (0, 90, 230), "debris": (220, 0, 0),
                   "text": (170, 170, 170)}[r["class"]]
            cv2.rectangle(t, (x0, y0), (x1, y1), col, 3)
        cv2.putText(t, f"p{p['page']}", (6, 22), cv2.FONT_HERSHEY_SIMPLEX, 0.7, (200, 0, 200), 2)
        tiles.append(t)
    h = max(t.shape[0] for t in tiles)
    tiles = [cv2.copyMakeBorder(t, 0, h - t.shape[0], 0, 4, cv2.BORDER_CONSTANT, value=(255, 255, 255)) for t in tiles]
    rows = [np.hstack(tiles[i:i + per_row]) for i in range(0, len(tiles), per_row)]
    wmax = max(r.shape[1] for r in rows)
    rows = [cv2.copyMakeBorder(r, 0, 4, 0, wmax - r.shape[1], cv2.BORDER_CONSTANT, value=(255, 255, 255)) for r in rows]
    head = np.full((60, wmax, 3), 255, np.uint8)
    title = f"{label}: {decision['kind'].upper()}" + ("" if decision["kind"] != "hybrid" else
                                                       (" (greyscale)" if decision["grayscale"] else " (colour)"))
    title += "" if decision["confident"] else "   [CHECK]"
    cv2.putText(head, title, (8, 26), cv2.FONT_HERSHEY_SIMPLEX, 0.8, (0, 0, 0), 2)
    cv2.putText(head, "green = picture kept in grey/colour   blue = line art (kept sharp in B&W)   red = ignored as scanner debris   grey = text (ignored)",
                (8, 50), cv2.FONT_HERSHEY_SIMPLEX, 0.5, (80, 80, 80), 1)
    Image.fromarray(np.vstack([head] + rows)).save(out_path)


def images_are_bilevel(paths, k=8):
    """True when sampled page images hold only black and white: 1-bit images, or grey images with
    nothing between (more than a few stray pixels of grey, and it is a grey scan)."""
    from PIL import Image
    import numpy as np
    if not paths:
        return False
    step = max(1, len(paths) // k)
    for p in paths[::step][:k]:
        try:
            with Image.open(p) as im:
                if im.mode == "1":
                    continue
                g = np.asarray(im.convert("L"))
        except Exception:
            return False
        if np.count_nonzero((g > 8) & (g < 247)) > 0.0005 * g.size:
            return False
    return True


def pdf_looks_bilevel(path, k=8):
    """True when the book's page images are black and white to the eye although they are not stored
    as 1-bit (an 8-bit palette image of black and white, as Acrobat leaves behind): sampled from the
    inside of the book (jackets and plates are skipped), the full-page images hold nothing but
    near-black and near-white pixels -- more than a few stray mid-tones and it is a grey scan."""
    import fitz
    import numpy as np
    try:
        doc = fitz.open(path)
        n = len(doc)
        lo, hi = (3, n - 3) if n > 12 else (0, n)
        step = max(1, (hi - lo) // k)
        seen = 0
        for i in range(lo, hi, step)[:k]:
            page = doc[i]
            area = page.rect.width * page.rect.height or 1
            for info in psp.drawn_image_info(page):
                bx = info["bbox"]
                if max(0.0, (bx[2] - bx[0]) * (bx[3] - bx[1])) / area < 0.7 or not info.get("xref"):
                    continue
                pix = fitz.Pixmap(doc, info["xref"])
                if pix.colorspace is not None and pix.colorspace.n > 1:
                    pix = fitz.Pixmap(fitz.csGRAY, pix)
                elif pix.alpha:
                    pix = fitz.Pixmap(pix, 0)
                g = np.frombuffer(pix.samples, np.uint8)
                if np.count_nonzero((g > 64) & (g < 192)) > 0.0005 * g.size:
                    return False
                seen += 1
        return seen >= 3
    except Exception:
        return False


def classify(input_path, sheet_path=None, progress=None, cancel_event=None, max_workers=None, sample=SAMPLE_PAGES,
             on_worker=None):
    """Classifies one book (a PDF or a folder of page images). on_worker(pid)
    is called for each sample-page worker process (the GUI ties them to its
    own lifetime with it)."""
    def report(msg):
        if progress:
            progress(msg)

    def check():
        if cancel_event is not None and cancel_event.is_set():
            raise Cancelled()

    t0 = time.time()
    label = os.path.basename(os.path.normpath(input_path))
    if os.path.isdir(input_path):
        kind, refs, path = "image_dir", psp.find_image_files(input_path), input_path
        structure = None
    else:
        structure = pdf_structure(input_path)
        if structure["kind"] == "vector":
            saving = vector_saving_estimate(input_path)
            return {"label": label, "kind": "vector", "confident": True, "flags": [], "seconds": time.time() - t0,
                    "reasons": [f"{structure['counts']['vector']} of {sum(structure['counts'].values())} sampled "
                                f"pages are drawn as text in fonts",
                                f"lossless optimize: at least {saving / 1e6:.1f} MB of duplicated font tables "
                                f"to remove, plus recompression"]}
        if structure["kind"] == "already_optimal":
            return {"label": label, "kind": "already_optimal", "confident": True, "flags": [],
                    "seconds": time.time() - t0,
                    "reasons": ["every sampled page is already a black-and-white JBIG2 scan -- nothing to gain "
                                "from re-encoding; lossless re-save only"]}
        kind, path = "pdf", input_path
        refs = list(range(structure["pages"]))
    n = len(refs)
    if n == 0:
        raise ValueError("no pages found")
    lo, hi = int(n * 0.05), max(int(n * 0.95), int(n * 0.05) + 1)   # skip covers / endpapers
    body = refs[lo:hi] or refs
    k = min(sample, len(body))
    picks = [(body[int(i * (len(body) - 1) / max(1, k - 1))], lo + int(i * (len(body) - 1) / max(1, k - 1)) + 1)
             for i in range(k)]
    tasks = [(kind, path, ref, page_no) for ref, page_no in picks]
    workers = max_workers or max(1, min(len(tasks), os.cpu_count() or 2))
    report(f"{label}: checking {len(tasks)} sample pages on {workers} workers...")
    pool = multiprocessing.get_context("spawn").Pool(processes=workers)
    if on_worker is not None:
        for proc in getattr(pool, "_pool", []):
            on_worker(proc.pid)
    pages = []
    try:
        pending = [pool.apply_async(_page_worker, (t,)) for t in tasks]
        last_done = time.time()
        while pending:
            check()
            done = [a for a in pending if a.ready()]
            if not done:
                if time.time() - last_done > STALL_SECONDS:
                    raise TimeoutError(f"no sample page finished in {STALL_SECONDS // 60} minutes")
                time.sleep(0.2)
                continue
            last_done = time.time()
            for a in done:
                pending.remove(a)
                try:
                    pages.append(a.get())
                except Exception as e:
                    report(f"   (a sample page failed: {e})")
            report(f"{label}: {len(pages)} of {len(tasks)} sample pages checked...")
        # Photographs on every page, not just the samples: a book's plates
        # are few and the samples missed them (Haganah in Tel Aviv's photos
        # and cover went to black and white). A quick look at small previews.
        report(f"{label}: looking for photographs on all {len(body)} pages (and plates near the front and back)...")
        photos = []
        for ref, share, colour in pool.imap_unordered(_photo_worker, [(kind, path, r) for r in body], chunksize=8):
            check()
            if share >= PHOTO_PAGE_SHARE:
                photos.append((ref, share, colour))
        # The pages near the front and back (skipped above as covers and endpapers) count too when
        # their picture stands on white paper: a book's frontispiece (Turgenieff, 2026-11-23). The very
        # first and last page are the covers and stay out of it.
        in_body = set(body)
        edge = [r for r in refs[1:-1] if r not in in_body]
        for ref, share, colour in pool.imap_unordered(_edge_photo_worker, [(kind, path, r) for r in edge], chunksize=4):
            check()
            if share >= PHOTO_PAGE_SHARE:
                photos.append((ref, share, colour))
        pool.close()
    except BaseException:
        pool.terminate()
        raise
    finally:
        pool.join()
    pages.sort(key=lambda p: p["page"])
    decision = _decide(pages)
    if photos and decision["kind"] == "mono" and len(photos) >= PHOTO_BOOK_PAGES:
        decision["kind"] = "hybrid"
        decision["grayscale"] = not any(c for _r, _s, c in photos)
        decision["reasons"] = [f"photographs on {len(photos)} of {len(body)} pages -> pictures kept, text black and white",
                               "real colour in them -> keep colour" if not decision["grayscale"] else
                               "no real colour in them (paper tint removed) -> greyscale pictures"] + decision["reasons"][1:]
    elif photos:
        decision["reasons"].append(f"photographs on {len(photos)} page(s) -- those pages keep their pictures")
    if structure is not None and structure.get("bilevel_only") and decision["kind"] == "hybrid":
        # Black-and-white scans: a photo is already a pattern of dots, and
        # nothing in them can need grey (Keegan: JBIG2 pages, sent to hybrid
        # for its dotted photos, 2026-10-06).
        decision["kind"] = "mono"
        decision["reasons"] = ["the scans are black and white already -- nothing in them can need grey "
                               "or colour"] + decision["reasons"]
    if (structure is not None and structure.get("jbig2_any") and decision["kind"] == "mono"
            and not decision.get("ocr_only")):
        # plain 1-bit JBIG2 page images (no OCR layer yet, else the 'already optimal' answer came earlier)
        report(f"{label}: checking whether the JBIG2 is already tight...")
        try:
            good, why = jbig2_input_is_decent(path)
        except Exception as e:
            good, why = False, f"JBIG2 check failed ({type(e).__name__}); normal processing"
        decision["reasons"].append(why)
        if good:
            decision["ocr_only"] = True
    if decision["kind"] == "hybrid":
        report(f"{label}: checking whether the text is already pure black and white...")
        page_no = (lambda r: refs.index(r) + 1) if kind == "image_dir" else (lambda r: r + 1)
        decision["messy"], why = scan_is_messy(kind, path, refs, page_no, check, on_worker, max_workers)
        decision["messy_why"] = why
        decision["reasons"].append(why)
        if structure is not None and structure.get("stencil_ready") and decision["messy"] is False:
            # Clean text that is already a JBIG2 stencil: nothing to clean or re-encode -- the
            # pages stay as they are and only the OCR is checked / redone (user, 2026-11-13:
            # Comintern Communist International Old Ser. No.03 was rebuilt page by page,
            # 10 pages turned, its photos re-compressed).
            decision["ocr_only"] = True
            decision["reasons"].append(
                f"the text is already a 1-bit JBIG2 stencil on {structure['stencil_pages']} of "
                f"{structure['counts']['scan']} sampled pages -> pages left untouched, OCR only")
    if decision.get("open_face") and decision.get("ocr_only"):
        # Two-page spreads need splitting, and OCR-only leaves every page untouched
        # (Gilroy, Against Race, 2026-12-17: JBIG2 spreads came out as spreads).
        decision["ocr_only"] = False
        decision["reasons"].append("the pages are two-page spreads -> they must be split, so the pages "
                                   "cannot be left untouched (normal processing)")
    if decision["open_face"] and not decision["sideways"]:
        # Can the spine be found? The same finder the run uses, on the sampled spreads; a book
        # whose spines are often unclear is marked "check" (user, 2026-10-20 -- Passaic's
        # spreads were cut through the text before the finder was fixed).
        report(f"{label}: looking for the spine on the sampled spreads...")
        sure = unsure = 0
        for ref, _no in picks:
            check()
            try:
                if kind == "image_dir":
                    is_spread, x, method, conf, _c = psp._spine_worker(ref, 0)
                else:
                    import fitz
                    with fitz.open(path) as d:
                        pg = d[ref]
                        if pg.rect.width < pg.rect.height * psp.SPREAD_ASPECT:
                            continue
                        z = psp.SPINE_WORK_WIDTH / max(1.0, pg.rect.width)
                        pm = pg.get_pixmap(matrix=fitz.Matrix(z, z), colorspace=fitz.csGRAY, alpha=False)
                    g = np.frombuffer(pm.samples, np.uint8).reshape(pm.height, pm.width)
                    is_spread = True
                    x, method, conf, _c = psp.find_spine_x(g)
            except Exception:
                continue
            if not is_spread:
                continue
            if x is not None and conf >= 0.5:
                sure += 1
            else:
                unsure += 1
        if unsure >= 2 and unsure >= 0.25 * (sure + unsure):
            decision["flags"].append(f"spine unclear on {unsure} of {sure + unsure} sampled spreads -- "
                                     f"check the page splits")
            decision["confident"] = False
        elif sure + unsure:
            decision["reasons"].append(f"spine found clearly on {sure} of {sure + unsure} sampled spreads")
    if structure is not None and structure["kind"] == "mixed":
        decision["flags"].append("PDF mixes scanned and text pages")
        decision["confident"] = False
    if sheet_path:
        review_sheet(pages, decision, label, sheet_path)
    # already black and white (every sampled page): Stage 2 AUTO keeps such pages' pixels
    decision["bilevel"] = ((bool(structure.get("bilevel_only")) or pdf_looks_bilevel(input_path))
                          if structure is not None else images_are_bilevel(refs))
    decision.update(label=label, seconds=time.time() - t0, sampled=len(pages), book_pages=n,
                    regions=[(p["page"], r) for p in pages for r in p["regions"]])
    return decision


def detect_for_run(input_path, want_messy, want_split, cancel_event=None, on_worker=None, max_workers=2):
    """The Mono/Hybrid tabs' "Detect per book" (user, 2026-10-25): what the Auto tab finds for
    one book, without its plan -- (messy, open_face, notes). Open-face needs the sample-page
    check (classify, which also finds clean/messy when it sees pictures); clean/messy alone
    only the purity check. None for what wasn't asked."""
    def check():
        if cancel_event is not None and cancel_event.is_set():
            raise Cancelled()

    messy = open_face = None
    notes = []
    if want_split:
        r = classify(input_path, cancel_event=cancel_event, max_workers=max_workers, on_worker=on_worker)
        open_face = bool(r.get("open_face"))
        notes.append("two pages per image -> spreads split" if open_face else "one page per image -> not split")
        if want_messy and r.get("messy") is not None:
            messy = r["messy"]
            notes.append(r.get("messy_why", ""))
    if want_messy and messy is None:
        if os.path.isdir(input_path):
            kind, path, refs = "image_dir", input_path, psp.find_image_files(input_path)
            page_no = lambda r: refs.index(r) + 1
        else:
            import fitz
            with fitz.open(input_path) as d:
                refs = list(range(d.page_count))
            kind, path, page_no = "pdf", input_path, (lambda r: r + 1)
        messy, why = scan_is_messy(kind, path, refs, page_no, check, on_worker, max_workers)
        notes.append(why)
    if not want_messy:
        messy = None
    return messy, open_face, notes