"""Removes pencil marks, stains and other marks that lie in the MARGINS of a text page -- and nothing else.

The rule is deliberately narrow: the text area is the box the page's letters make; a mark is removed only when it
lies completely outside that box (and a small tolerance around it). Anything inside the text area, anything that
touches or overlaps it, is never removed -- not a pencil underline, not a bracket joined to a letter, not a speck.
(Specks are the despeckle setting's job, with the thresholds the user enters.)

Pages that are not ordinary text (too few letter-sized marks: maps, pictures, index lists) are left alone.

Text is never a margin mark, however far from the text area it stands (user, 2026-12-11: a contents page lost
the "CH" of each "CHAPTER", its title, its page numbers and its folio -- the few marks beyond the indented
descriptions were exactly the outermost letters the text area leaves out). Before anything is removed:
  - a mark on a line of text, next to letters of the text area (or to marks already kept), is part of a word;
  - each group of remaining candidates is read by OCR (the candidates alone, the text area blanked out), when
    a reader is given: any mark inside a word OCR reads (a page number, a heading, a lone digit or roman
    numeral) stays.
Library stamps that OCR can read stay too: losing page content is worse than keeping a stray mark.
"""
import numpy as np
import cv2

LETTER_PX_600 = 38.0    # median height of a letter-sized mark in 600 dpi book text
TOLERANCE_PX_600 = 10   # the margin zone starts this far beyond the letters' box (at 600 dpi)
REFUSE_SHARE = 0.33     # a page that would lose over a third of its ink is left as it was
MIN_LETTERS = 150


MAX_OCR_GROUPS = 12     # more groups of candidates than this: the page is read by OCR once, whole


def _keep_word_parts(cand, x, y, w, h, letter, lh):
    """Candidates that continue a line of text: level with a letter inside the text area (or with a mark
    already kept) and at most a letter height from it. Spread mark by mark ("CH" + "APTER")."""
    kept = np.zeros(len(x), bool)
    anchor = letter & ~cand
    for _round in range(20):
        grew = False
        src = np.flatnonzero(anchor | kept)
        if len(src) == 0:
            break
        sx0, sx1 = x[src], x[src] + w[src]
        sy0, sy1 = y[src], y[src] + h[src]
        for i in np.flatnonzero(cand & ~kept & letter):
            ov = np.minimum(y[i] + h[i], sy1) - np.maximum(y[i], sy0)
            level = ov >= 0.5 * np.minimum(h[i], sy1 - sy0)
            gap = np.maximum(sx0 - (x[i] + w[i]), x[i] - sx1)
            if np.any(level & (gap <= 1.0 * lh)):
                kept[i] = grew = True
        if not grew:
            break
    return kept


def _keep_read_text(ink, cand_idx, lab, x, y, w, h, lh, read_words):
    """Candidates inside a word OCR reads. Groups of nearby candidates are read with a margin of their
    surroundings, so a word half inside the text area reads whole; many groups: the whole page, once."""
    H, W = ink.shape
    mask = np.isin(lab, cand_idx + 1).astype(np.uint8)
    k = max(3, int(lh))
    _n, glab, gst, _c = cv2.connectedComponentsWithStats(cv2.dilate(mask, np.ones((k, 2 * k), np.uint8)), 8)
    groups = gst[1:]
    if len(groups) > MAX_OCR_GROUPS:
        regions = [(0, 0, W, H)]
    else:
        mx, my = int(4 * lh), int(1.5 * lh)
        regions = [(max(0, gx - mx), max(0, gy - my), min(W, gx + gw + mx), min(H, gy + gh + my))
                   for gx, gy, gw, gh, _a in groups]
    # Only the candidates themselves are read: next to the text, a scribble and the word beside it
    # read as one "word" and the scribble was kept with it. (A letter that continues a word of the
    # text area is kept by _keep_word_parts already.)
    cand_ink = (mask > 0) & (ink > 0)
    words = []
    for rx0, ry0, rx1, ry1 in regions:
        crop = np.where(cand_ink[ry0:ry1, rx0:rx1], 0, 255).astype(np.uint8)
        try:
            found = read_words(crop, lh) or []
        except Exception:
            found = []
        words += [(rx0 + a, ry0 + b, rx0 + c, ry0 + d) for a, b, c, d in found]
    # Read once more, closely, whatever is left unread: each word-sized cluster of it on its own. A lone
    # character (a page number "3", a folio "v") reads as nothing among white paper, and a whole group
    # can read as only one of its words (Ouspensky p.155: "Chapter Eight" read as "Chapter", the
    # old-style folio "141" not at all, at the pipeline's resolution, 2026-12-11).
    def covered(i):
        return any(x[i] < b[2] and x[i] + w[i] > b[0] and y[i] < b[3] and y[i] + h[i] > b[1] for b in words)

    left = [int(i) for i in cand_idx if not covered(i)]
    if left:
        left_mask = np.isin(lab, np.array(left) + 1).astype(np.uint8)
        kw = max(3, int(0.8 * lh))           # letters of one word join; words a space apart stay apart
        _m, _wl, wst, _c2 = cv2.connectedComponentsWithStats(
            cv2.dilate(left_mask, np.ones((max(1, kw // 2), kw), np.uint8)), 8)
        clusters = sorted(wst[1:], key=lambda s: -s[4])[:4 * MAX_OCR_GROUPS]
        for bx0, by0, bw_, bh_, _a in clusters:
            bx1, by1 = bx0 + bw_, by0 + bh_
            if bh_ > 6 * lh or bw_ > 20 * lh or bh_ < 0.3 * lh:
                continue                     # not one line of letters (a title's display type is up to ~5 letters tall)
            p = max(2, int(0.3 * lh))
            cx0, cy0, cx1, cy1 = max(0, bx0 - p), max(0, by0 - p), min(W, bx1 + p), min(H, by1 + p)
            crop = np.where(cand_ink[cy0:cy1, cx0:cx1], 0, 255).astype(np.uint8)
            try:
                # text-sized: a lone page number, or a word of 2+ characters; taller (display type), a
                # word of 3+ -- a pencil tick or stroke reads as one character ("v", "4") at any size
                if (read_words(crop, lh, line=3) if bh_ > 2.5 * lh
                        else read_words(crop, lh, number=True) or read_words(crop, lh, line=2)):
                    words.append((bx0, by0, bx1, by1))
            except TypeError:                # a reader without line=: the page-number read only
                try:
                    if read_words(crop, lh, number=True):
                        words.append((bx0, by0, bx1, by1))
                except Exception:
                    pass
            except Exception:
                pass
    kept = set()
    for i in cand_idx:
        cx0, cy0, cx1, cy1 = x[i], y[i], x[i] + w[i], y[i] + h[i]
        if any(cx0 < b[2] and cx1 > b[0] and cy0 < b[3] and cy1 > b[1] for b in words):
            kept.add(int(i))
    return kept


def remove_margin_marks(ink, read_words=None):
    """ink: uint8, 1 = ink. Returns (cleaned ink, removed pixel count); the page itself when there is nothing to do.
    read_words(bilevel 0 = ink, letter height px, number=False) -> word boxes (x0, y0, x1, y1) OCR reads
    there; with number=True, whether the piece reads as one page number. None: no OCR."""
    n, lab, st, _c = cv2.connectedComponentsWithStats(ink, 8)
    if n < 2:
        return ink, 0
    x, y, w, h, a = (st[1:, i] for i in range(5))
    heights = h[(h > 8) & (a > 20) & (h < 200)]
    if len(heights) < MIN_LETTERS:
        return ink, 0
    lh = float(np.median(heights))
    S = float(np.clip(lh / LETTER_PX_600, 0.4, 3.0))
    # the letters: components of letter size (a stroke or blot much taller than a letter does not count)
    letter = (h >= 0.25 * lh) & (h <= 2.2 * lh) & (w <= 2.5 * lh) & (a >= 0.03 * lh * lh)
    if letter.sum() < MIN_LETTERS:
        return ink, 0
    tol = max(3, int(round(TOLERANCE_PX_600 * S)))
    x0 = int(np.percentile(x[letter], 0.5)) - tol
    x1 = int(np.percentile((x + w)[letter], 99.5)) + tol
    y0 = int(np.percentile(y[letter], 0.3)) - tol
    y1 = int(np.percentile((y + h)[letter], 99.7)) + tol
    # outside: the whole component lies beyond the box on at least one side
    outside = (x + w <= x0) | (x >= x1) | (y + h <= y0) | (y >= y1)
    if outside.any():
        outside &= ~_keep_word_parts(outside, x, y, w, h, letter, lh)
    if outside.any() and read_words is not None:
        cand_idx = np.flatnonzero(outside)
        for i in _keep_read_text(ink, cand_idx, lab, x, y, w, h, lh, read_words):
            outside[i] = False
    out = ink.copy()
    gone = 0
    for i in np.flatnonzero(outside):
        out[lab == i + 1] = 0
        gone += int(a[i])
    if gone == 0 or gone > REFUSE_SHARE * max(int(ink.sum()), 1):
        return ink, 0
    return out, gone


def clean_bilevel(bilevel, log=None, read_words=None):
    """The in-pipeline entry (before the JBIG2 encode, so the file is encoded once): bilevel is the page's
    uint8 0 = ink / 255 = paper array. Returns (new array, removed px), or (None, 0) when the page is left alone.
    read_words: see remove_margin_marks."""
    ink = (bilevel == 0).astype(np.uint8)
    new, gone = remove_margin_marks(ink, read_words)
    if gone <= 0:
        return None, 0
    return np.where(new > 0, 0, 255).astype(np.uint8), gone
