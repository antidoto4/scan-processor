"""Clears scan junk (edge lines, streaks, shadows, dust) outside each page's content box.

The rule (user, 2026-10-13): on a text page, everything outside the content -- the text the OCR found plus
the page's pictures -- is junk. So per page:

  1. Text page or not. Only pages whose OCR text looks like the book's ordinary text are touched: enough
     real words, the book's usual word height. Picture-only pages, facsimiles, maps, pages with a large
     drawing outside the text: left as they are (scan marks may stay there).
  2. Content box. The text layer's genuine words (made of real character ink, not OCR read off streak
     dashes): every word of 3+ letters and every line of 3+ words makes the core; short scraps join it only
     near it (page numbers, running heads, index numbers), chained outward but never across a wide gap. The box is the core
     plus one line height at the sides and four above/below (running head, page number, footnote mark),
     plus every picture's rectangle, plus the book's usual text block for that page side (median of the
     ordinary text pages' boxes) -- so print the OCR could not read is still content.
  3. Erase whole objects that lie wholly outside the box. Marks closer than a letter gap are one object
     (a number's digits, a frame's strokes); an object reaching into the box stays whole.
  4. Check: OCR the erased ink alone; if it reads as text, the page is left as it was (and reported).

Only the page's black-and-white text image changes, re-encoded losslessly (JBIG2 generic); pictures, OCR
layer and page boxes are untouched. Pages without such an image (colour-mode books) are skipped.

Usage: margin_clean.py IN.pdf OUT.pdf [--lang rus] [--preview DIR] [--pages 1,2,3]"""
import os, re, sys, subprocess, tempfile, numpy as np, cv2, fitz, pikepdf

JBIG2 = r"C:\msys64\mingw64\bin\jbig2.exe"
MIN_WORDS = 30          # a text page has at least this many real words ...
MIN_SHARE = 0.5         # ... and at least this share of the book's usual count
HEIGHT_TOL = 0.2        # its word height within this of the book's usual
SIDE_PAD, END_PAD = 1.0, 4.0    # box margins in line heights: at the sides / above and below
CHAIN_GAP = 2.0         # short words join the column across at most this many line heights
# a page number as OCR reads it: arabic, or a small roman one incl. its usual misreadings (vu, 1х, хи)
FOLIO = re.compile(r"^[\[(\-–—]*(\d{1,4}|[ivxlcdmIVXLCDMхХиu1]{1,7})[\])\-–—.,]*$")


def text_image(page):
    """(xref, rect) of the page's black-and-white text image (an image mask), or None."""
    for im in page.get_images(full=True):
        if im[8] == "JBIG2Decode" and im[4] == 1:
            rects = page.get_image_rects(im[0])
            if rects:
                return im[0], rects[0]
    return None


def picture_rects(page, text_xref):
    out = []
    for im in page.get_images(full=True):
        if im[0] != text_xref:
            out += list(page.get_image_rects(im[0]))
    return out


def genuine_words(page):
    """Text-layer words with a letter or digit whose own ink has a round or wide mark: OCR "words" read
    off streak dashes are made of thin upright dashes only (trotsky T08 p92/p140)."""
    pix = page.get_pixmap(colorspace=fitz.csGRAY, alpha=False)
    g = np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width)
    _n, lab, st, _c = cv2.connectedComponentsWithStats((g < 128).astype(np.uint8), 8)
    r0, out = page.rect, []
    for x in page.get_text("words"):
        if not any(ch.isalnum() for ch in x[4]):
            continue
        x0, y0 = max(int(x[0] - r0.x0), 0), max(int(x[1] - r0.y0), 0)
        ids = np.unique(lab[y0:int(x[3] - r0.y0) + 1, x0:int(x[2] - r0.x0) + 1])
        if any(st[k][2] >= 3 and st[k][3] < 3 * st[k][2] for k in ids[ids > 0]):
            out.append(x)
    return out


def letters(w):
    return sum(ch.isalpha() for ch in w[4])


def line_segments(words, lh):
    """Words grouped into line segments: same line, no horizontal gap over 3 line heights."""
    rows = []
    for w in sorted(words, key=lambda w: (w[1] + w[3]) / 2):
        cy = (w[1] + w[3]) / 2
        if rows and abs(cy - rows[-1][0]) < 0.5 * lh:
            rows[-1][1].append(w)
        else:
            rows.append([cy, [w]])
    segs = []
    for _cy, ws in rows:
        ws.sort(key=lambda w: w[0])
        cur = [ws[0]]
        for w in ws[1:]:
            if w[0] - cur[-1][2] > 3 * lh:
                segs.append(cur); cur = [w]
            else:
                cur.append(w)
        segs.append(cur)
    return segs


def script_lang(doc):
    """Tesseract language for the check OCR, from the book's own text layer: Cyrillic -> rus, Hebrew -> heb,
    else eng (the check only needs to read numbers and words in the book's script)."""
    t = "".join(doc[i].get_text() for i in range(0, len(doc), max(1, len(doc) // 20)))
    cyr = sum("Ѐ" <= c <= "ӿ" for c in t); heb = sum("֐" <= c <= "׿" for c in t)
    lat = sum(c.isascii() and c.isalpha() for c in t)
    return "rus" if cyr > max(heb, lat) else ("heb" if heb > lat else "eng")


def page_profile(page):
    """(genuine words, real-word count, median word height) -- the book reference is built from these."""
    words = genuine_words(page)
    real = [w for w in words if letters(w) >= 3]
    return words, len(real), (float(np.median([w[3] - w[1] for w in real])) if real else 0.0)


def content_box(words, lh, printed=None):
    """fitz Rect of the page's text content, or None. printed(word) -> True for a short word that is clearly
    printed characters standing on clean paper (a margin document or folio number), wherever it stands."""
    segs = line_segments(words, lh)
    # wherever characters are, there is content: every genuine word of 3+ letters counts, wherever it stands
    # (T08 p97: the printer's signature line "Сочинения. Т. VII." six lines below the text); only short
    # scraps must stand near the text (OCR reads "г", "1." off streaks)
    core = [w for s in segs if len(s) >= 3 for w in s] + [w for w in words if letters(w) >= 3]
    if printed is not None:
        core += [w for w in words if w not in core and printed(w)]
    if not core:
        return None
    x0, y0 = min(w[0] for w in core), min(w[1] for w in core)
    x1, y1 = max(w[2] for w in core), max(w[3] for w in core)
    rest = sorted((w for w in words if w not in core), key=lambda w: w[0])
    grew = True
    while grew:          # join nearby words, chained outward (index numbers, running heads, page numbers)
        grew = False
        for w in rest:
            if x0 <= w[0] and w[2] <= x1 and y0 <= w[1] and w[3] <= y1:
                continue
            near_x = w[0] <= x1 + CHAIN_GAP * lh and w[2] >= x0 - CHAIN_GAP * lh
            near_y = w[1] <= y1 + END_PAD * lh and w[3] >= y0 - END_PAD * lh
            if near_x and near_y:
                x0, y0, x1, y1 = min(x0, w[0]), min(y0, w[1]), max(x1, w[2]), max(y1, w[3]); grew = True
    return fitz.Rect(x0 - SIDE_PAD * lh, y0 - END_PAD * lh, x1 + SIDE_PAD * lh, y1 + END_PAD * lh)


def junk_of(page, ink, rect, words, lh, pics, block=None, all_words=None):
    """(mask of marks to erase, reason or None). Mask None: leave the page. all_words: the page's whole
    text layer, for its page number."""
    H, W = ink.shape
    sx, sy = W / rect.width, H / rect.height
    # printed characters anywhere are content -- margin document numbers, folio numbers, "-7-" (Rise of
    # Israel, user 2026-10-13). A short OCR word counts wherever it stands when its ink is letter-sized and
    # stands on clean paper; OCR scraps read off a streak sit in a column of noise (T08 p92), 2026-10-13
    def printed(w):
        x0, y0 = int((w[0] - rect.x0) * sx), int((w[1] - rect.y0) * sy)
        x1, y1 = int((w[2] - rect.x0) * sx) + 1, int((w[3] - rect.y0) * sy) + 1
        own = ink[max(0, y0):y1, max(0, x0):x1]
        if not own.any():
            return False
        rows = np.nonzero(own.any(axis=1))[0]
        hh = (rows[-1] - rows[0] + 1) / sy
        if not 0.5 * lh <= hh <= 1.6 * lh:
            return False
        m = int(2 * lh * sy)
        around = ink[max(0, y0 - 3 * m):y1 + 3 * m, max(0, x0 - m):x1 + m].sum() - own.sum()
        return around <= 0.15 * own.sum()
    box = content_box(words, lh, printed)
    if box is None:
        return None, "no text lines"
    # the page number is content: a lone number heading or ending the page, above or below the text,
    # whatever its ink looks like at a coarse render (Mandelstam, Stone: "53", "111", "ix" under short
    # poems were erased -- the book's usual block, half poem pages, ended far above them; 2026-10-24)
    if all_words:
        for w in (min(all_words, key=lambda w: w[1]), max(all_words, key=lambda w: w[3])):
            alone = not any(v is not w and abs((v[1] + v[3]) / 2 - (w[1] + w[3]) / 2) < 0.5 * lh for v in all_words)
            if alone and FOLIO.match(w[4]) and box.x0 - 3 * lh <= (w[0] + w[2]) / 2 <= box.x1 + 3 * lh:
                box |= fitz.Rect(w[:4])
        # ... and the number standing at the end of the running head or the last line, however far it
        # sits from the words of that line ("EUGENE ONEGIN          133"; Arndt Onegin, 2026-12-03: the
        # number lay beyond the chain gap and `printed` saw the poem lines near it, so it was erased)
        for ext, pick in ((min(all_words, key=lambda w: w[1]), min), (max(all_words, key=lambda w: w[3]), max)):
            cy = (ext[1] + ext[3]) / 2
            line = sorted((v for v in all_words if abs((v[1] + v[3]) / 2 - cy) < 0.5 * lh), key=lambda v: v[0])
            if len(line) >= 2:
                for w in (line[0], line[-1]):
                    if FOLIO.match(w[4]) and w[3] - w[1] <= 2 * lh:
                        box |= fitz.Rect(w[:4])
    # the book's usual text block always counts as content: text the OCR could not read (faint or
    # smudged print, a missed page number) stands there (T03 CH1 p72/p304/p551, T02 CH2 p366), 2026-10-13
    if block is not None:
        box = box | block
    keep = np.zeros((H, W), bool)
    def mark(r, pad=0):
        keep[max(0, int((r.y0 - rect.y0) * sy - pad)):max(0, int((r.y1 - rect.y0) * sy + pad)),
             max(0, int((r.x0 - rect.x0) * sx - pad)):max(0, int((r.x1 - rect.x0) * sx + pad))] = True
    mark(box)
    for r in pics:
        mark(r, pad=0.5 * lh * sy)
    n, lab, st, _c = cv2.connectedComponentsWithStats(ink.astype(np.uint8), 8)
    # whole objects: marks closer together than a letter gap (the digits of a number, the strokes of a
    # frame) are one object, and an object reaching into the box stays whole (T02 CH2 p362: "322" cut to
    # "2" by the box edge; T03 CH1 p364: a frame line half erased), 2026-10-13
    gap = max(1, int(0.4 * lh * sy))
    _gn, glab = cv2.connectedComponents(cv2.dilate(ink.astype(np.uint8), np.ones((gap, gap), np.uint8)), 8)
    held = np.unique(glab[keep & ink])
    keep |= np.isin(glab, held[held > 0]) & ink
    drop = np.zeros(n, bool)
    for k in range(1, n):
        x, y, w, h, _a = st[k]
        if keep[y:y + h, x:x + w].any():
            continue
        if w >= 0.1 * W and h >= 0.1 * H:
            # a sizeable two-dimensional thing outside the text: a drawing, a map -- not a text page
            return None, "large drawing outside the text"
        drop[k] = True
    if not drop.any():
        return None, None
    junk = drop[lab]
    # a page number the text layer missed: the lowest or highest object to be erased, letter-sized,
    # within the text's width, that OCR reads as a number stays (Mandelstam, Stone p.77, 2026-10-24)
    _gn2, olab, ost, _oc = cv2.connectedComponentsWithStats(
        cv2.dilate(junk.astype(np.uint8), np.ones((gap, gap), np.uint8)), 8)      # a number's digits: one object
    objs = [k for k in range(1, _gn2) if ost[k][4]]
    bx0, bx1 = (box.x0 - rect.x0) * sx, (box.x1 - rect.x0) * sx
    for k in {min(objs, key=lambda k: ost[k][1], default=None), max(objs, key=lambda k: ost[k][1] + ost[k][3], default=None)} - {None}:
        x, y, w, h, _a = ost[k]
        if not (0.4 * lh * sy <= h <= 2 * lh * sy and w <= 5 * lh * sx and bx0 <= x + w / 2 <= bx1):
            continue
        if reads_as_folio(np.where(junk[y:y + h, x:x + w], 0, 255).astype(np.uint8)):
            junk[olab == k] = False
    if not junk.any():
        return None, None
    return junk, None


def reads_as_folio(img):
    """True when OCR reads the image (white paper, black ink) as one page number."""
    import pytesseract
    from PIL import Image
    img = cv2.copyMakeBorder(img, 20, 20, 20, 20, cv2.BORDER_CONSTANT, value=255)
    try:
        t = pytesseract.image_to_string(Image.fromarray(img), lang="eng",
                                        config="--psm 7 -c tessedit_char_whitelist=0123456789ivxlcdmIVXLCDM")
    except Exception:
        return False
    toks = t.split()
    return len(toks) == 1 and bool(FOLIO.match(toks[0]))


def reads_as_text(junk, lang):
    """True when OCR finds a word in the erased ink alone."""
    import pytesseract
    from PIL import Image
    ys, xs = np.nonzero(junk)
    img = np.where(junk, 0, 255).astype(np.uint8)
    img = cv2.resize(img, (img.shape[1] // 2, img.shape[0] // 2), interpolation=cv2.INTER_AREA)
    d = pytesseract.image_to_data(Image.fromarray(img), lang=lang, config="--psm 11",
                                  output_type=pytesseract.Output.DICT)
    for t, c in zip(d["text"], d["conf"]):
        try:
            c = float(c)
        except (TypeError, ValueError):
            continue
        t = (t or "").strip()
        if c >= 80 and sum(ch.isalnum() for ch in t) >= 2:
            return t
    return None


def encode_generic(bits, workdir, jbig2=None):
    """jbig2enc generic region (lossless), PDF mode. bits: True = ink."""
    png = os.path.join(workdir, "p.png")
    cv2.imwrite(png, np.where(bits, 0, 255).astype(np.uint8))
    prefix = os.path.join(workdir, "o")
    r = subprocess.run([jbig2 or JBIG2, "-p", "-b", prefix, png], capture_output=True)
    if r.returncode:
        raise RuntimeError(r.stderr.decode(errors="replace"))
    if r.stdout:
        return r.stdout
    cand = [f for f in os.listdir(workdir) if f.startswith("o")]
    return open(os.path.join(workdir, cand[0]), "rb").read()


def image_polarity(doc, pages):
    """+1 when a stored text-image bit of 1 is ink, -1 when it is paper (a plain 1-bit grey image, as other
    tools write: Rise of Israel vol 27), 0 when the decoded images don't agree with the pages as rendered
    either way -- then the book is left alone. Read from the rendered page, not assumed (2026-10-13)."""
    cs = []
    for i in pages:
        page = doc[i]; ti = text_image(page)
        if not ti:
            continue
        xref, rect = ti
        raw = decode(doc, xref)
        pix = page.get_pixmap(matrix=fitz.Matrix(0.5, 0.5), clip=rect, colorspace=fitz.csGRAY, alpha=False)
        shown = (np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width) < 128).astype(float)
        small = cv2.resize(raw.astype(np.float32), (pix.width, pix.height), interpolation=cv2.INTER_AREA)
        if small.std() == 0 or shown.std() == 0:
            continue
        cs.append(float(np.corrcoef(small.ravel(), shown.ravel())[0, 1]))
    if not cs:
        return 0
    c = float(np.median(cs))
    return 1 if c > 0.2 else (-1 if c < -0.2 else 0)


def decode(doc, xref):
    pm = fitz.Pixmap(doc, xref)
    return np.frombuffer(pm.samples, np.uint8).reshape(pm.height, pm.width, pm.n)[:, :, -1] > 127


def preview(ink, junk, path):
    v = cv2.cvtColor(np.where(ink, 0, 255).astype(np.uint8), cv2.COLOR_GRAY2BGR)
    v[junk] = (0, 0, 255)
    h = 1100
    cv2.imwrite(path, cv2.resize(v, (int(v.shape[1] * h / v.shape[0]), h), interpolation=cv2.INTER_AREA))


def clean(src, dst, lang="eng", preview_dir=None, only=None, log=print, jbig2=None):
    """Returns a report dict. Writes dst (a copy of src when nothing changes)."""
    import pytesseract
    doc = fitz.open(src)
    pdf = pikepdf.open(src)
    pages = [i for i in range(len(doc)) if (not only or i + 1 in only)]
    prof = {}
    for i in range(len(doc)):
        if text_image(doc[i]):
            prof[i] = page_profile(doc[i])
    typical = [(nw, h) for _w, nw, h in prof.values() if nw >= MIN_WORDS]
    rep = dict(cleaned=0, skipped={}, refused=[], erased_px=0)
    if len(typical) < 10:
        log("  margin clean: too few text pages -- left as it is")
        pdf.save(dst); return rep
    ref_n = float(np.median([t[0] for t in typical])); ref_h = float(np.median([t[1] for t in typical]))
    pol = image_polarity(doc, sorted(prof)[::max(1, len(prof) // 8)][:8])
    if pol == 0:
        log("  margin clean: the text images don't match the pages as shown -- left as it is")
        pdf.save(dst); return rep
    inv = pol < 0
    # the book's usual text block, by page side: median edges of the ordinary text pages' own boxes
    sides = {0: [], 1: []}
    for i, (w, nw, h) in prof.items():
        if nw >= max(MIN_WORDS, MIN_SHARE * ref_n) and abs(h / ref_h - 1) <= HEIGHT_TOL:
            b = content_box(w, ref_h)
            if b is not None:
                sides[i % 2].append(tuple(b))
    allb = sides[0] + sides[1]
    block = {}
    for par in (0, 1):
        bs = sides[par] if len(sides[par]) >= 5 else allb
        block[par] = fitz.Rect(*(float(np.median([b[k] for b in bs])) for k in range(4))) if bs else None
    expect = {}
    with tempfile.TemporaryDirectory() as tmp:
        for i in pages:
            if i not in prof:
                continue
            words, nreal, wh = prof[i]
            why = None
            if nreal < max(MIN_WORDS, MIN_SHARE * ref_n):
                why = "not a text page"
            elif abs(wh / ref_h - 1) > HEIGHT_TOL:
                why = "text unlike the book's"
            page = doc[i]
            xref, rect = text_image(page)
            if why is None:
                ink = decode(doc, xref) ^ inv
                lh = ref_h      # line height in pt: the book's word height
                junk, why = junk_of(page, ink, rect, words, lh, picture_rects(page, xref), block[i % 2],
                                    page.get_text("words"))
                if junk is not None:
                    t = reads_as_text(junk, lang)
                    if t:
                        rep["refused"].append((i + 1, t)); continue
                    if preview_dir:
                        preview(ink, junk, os.path.join(preview_dir, f"p{i + 1:04d}.png"))
                    new = ink & ~junk
                    obj = pdf.get_object(xref, 0)
                    obj.write(encode_generic(new ^ inv, tmp, jbig2), filter=pikepdf.Name.JBIG2Decode)
                    if "/DecodeParms" in obj:
                        del obj["/DecodeParms"]
                    expect[i] = new
                    rep["cleaned"] += 1; rep["erased_px"] += int(junk.sum())
                    continue
            if why:
                rep["skipped"][why] = rep["skipped"].get(why, 0) + 1
    tmpdst = dst + ".mc.tmp"
    pdf.save(tmpdst); pdf.close()
    # self-check: each changed image decodes to exactly what was meant; text layer and pictures unchanged
    out = fitz.open(tmpdst)
    for i in range(len(doc)):
        if out[i].get_text() != doc[i].get_text():
            raise RuntimeError(f"text layer changed on page {i + 1}")
        if i in expect:
            xr, _r = text_image(out[i])
            if not np.array_equal(decode(out, xr) ^ inv, expect[i]):
                raise RuntimeError(f"self-check failed on page {i + 1}")
    out.close(); doc.close()
    os.replace(tmpdst, dst)
    log(f"  margin clean: {rep['cleaned']} page(s) cleaned ({rep['erased_px']:,} ink pixels); left as they are: "
        + (", ".join(f"{v} {k}" for k, v in rep["skipped"].items()) or "none")
        + (f"; refused (erased ink read as text): {len(rep['refused'])}" if rep["refused"] else ""))
    return rep


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")   # only when run as a script: the app's log writer has no reconfigure
    a = sys.argv[1:]
    lang = a[a.index("--lang") + 1] if "--lang" in a else "eng"
    pv = a[a.index("--preview") + 1] if "--preview" in a else None
    only = {int(x) for x in a[a.index("--pages") + 1].split(",")} if "--pages" in a else None
    if pv:
        os.makedirs(pv, exist_ok=True)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import process_scanned_pdf as psp
    psp.check_tesseract_availability(lambda m: None)
    r = clean(a[0], a[1], lang, pv, only)
    for p, t in r["refused"]:
        print(f"  refused p{p}: erased ink reads {t!r}")
