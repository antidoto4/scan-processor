#!/usr/bin/env python3
"""
text_advisor.py -- "Analyze & recommend" for Text compression.

JBIG2 stores each distinct letter shape once in a "dictionary" shared by a
chunk of pages. Bigger chunks usually mean a smaller file but slower
encoding -- and how much of each varies enormously by book. Measured on real
books (see the calibration in the project notes):

    Tarot (clean flatbed, 681 p.)   60-page chunks 15.6 MB / 67 s,
                                    one dictionary 11.0 MB / 252 s  (-30%)
    Amin (clean, 206 p.)            4.1 MB / 14 s  ->  3.0 MB / 19 s (-26%)
    Hebrew (small pages, 133 p.)    2.1 MB / 9 s   ->  2.0 MB / 18 s (-5%)
    Trotsky (photographed, 120 p.)  30-page chunks 4.79 MB / 99 s,
                                    60: 4.78 MB / 320 s, 120: 4.76 MB / 732 s

So a formula from page count and page size can't predict it; a short test
on the book itself can. This module:

  1. converts ~40 pages spread through the book to black and white (a quick
     version of the real conversion), in parallel worker processes;
  2. encodes them as two 20-page chunks and as one 40-page dictionary,
     giving this book's size saving and time growth per doubling of the
     chunk size -- stopping early (and trying smaller chunks instead) when
     the book turns out slow, as photographed books with grainy, never-quite-
     matching letters are;
  3. projects the whole book's text size and encoding time for a few chunk
     settings and recommends one.
"""
import os
import glob
import math
import time
import tempfile
import multiprocessing

import numpy as np
import cv2
from PIL import Image

import process_scanned_pdf as psp

Image.MAX_IMAGE_PIXELS = None

SAMPLE_PAGES = 32
SLOW_SECONDS_PER_PAGE = 0.25    # slower than this per page = a "noisy" book (clean books measured 0.07, noisy 0.5+)
MIN_WORTHWHILE_SAVING = 0.05    # recommend one dictionary only if it saves at least 5%
MAX_TIME_FACTOR = 4.0           # ...and costs at most 4x the 60-page encoding time...
MAX_EXTRA_SECONDS = 15 * 60     # ...or at most 15 extra minutes, whichever allows more

# The sample compares chunks of 16 vs 32 pages; a book's behaviour at that size
# understates what happens at hundreds of pages. Measured against full real
# runs of three clean books (Tarot, Amin, Hebrew), the true per-doubling size
# saving was 1.1-2.6x and the time growth 2.9-6.2x what the sample showed --
# so extrapolations are corrected by the middle of that spread and shown as a
# range from its ends. (The baseline itself -- the sample's own chunk size
# scaled to the book -- projected within ~10% on all three.)
SIZE_CORRECTION = (1.1, 1.6, 2.6)   # low, middle, high
TIME_CORRECTION = (2.9, 4.5, 6.2)
# Noisy books already show their steep time growth in the sample itself
# (Trotsky: 8 -> 16 pages behaved like the full runs' 30 -> 60 -> 120), so
# their rates are used as measured, with a modest range.
NOISY_CORRECTION = (0.8, 1.0, 1.25)


class Cancelled(Exception):
    pass


def _eta_text(started, done, total):
    """"about 1 min 20 s left" for a parallel step, from how fast it's going."""
    if done <= 0:
        return ""
    left = (time.time() - started) / done * (total - done)
    if left < 60:
        return f"about {max(5, int(round(left / 5.0)) * 5)} s left"
    return f"about {int(left // 60)} min {int(left % 60 // 10) * 10:02d} s left"


def _book_pages(input_path, recursive, page_range):
    """(label, kind, refs): the first book an input would process, and its
    page references (image files, or page indices for a PDF)."""
    import hybrid_advisor
    book = hybrid_advisor.first_book(input_path, recursive)
    if book is None:
        raise ValueError("No image folder or PDF found at this path.")
    kind, path, label = book
    if kind == "djvu":
        raise ValueError("DjVu input isn't supported by this analysis.")
    if kind == "image_dir":
        refs = psp.find_image_files(path)
    else:
        import pikepdf
        with pikepdf.open(path) as pdf:
            refs = list(range(len(pdf.pages)))
    if page_range is not None:
        refs = refs[page_range.start:page_range.stop]
    if not refs:
        raise ValueError("No pages to analyze in this book (check the page range).")
    return label, kind, path, refs


def _binarize_sample_page(task):
    """Worker: one sample page -> 1-bit TIFF, through the REAL page conversion
    for the chosen mode and settings -- verified necessary: a quick generic
    binarization turned a hybrid book's pictures into dithered dot patterns
    that the real hybrid conversion keeps out of the text layer, and projected
    4x the text size and 7x the encoding time (Place, Tarot Mysticism)."""
    kind, path, ref, out_path, s = task
    if s["mode"] == "hybrid":
        import hybrid_advisor
        res = hybrid_advisor.analyze_page({"kind": kind, "ref": ref if kind == "image_dir" else path,
                                           "index": ref if kind != "image_dir" else 0, "settings": s})
        if res.get("bilevel") is None:
            return None
        bits, shape = res["bilevel"]
        ink = np.unpackbits(bits, count=shape[0] * shape[1]).reshape(shape).astype(bool)
        bilevel = np.where(ink, 0, 255).astype(np.uint8)
    else:
        if kind == "image_dir":
            rgb, dpi, _w, _h = psp.load_image_frame(Image.open(ref), dpi_mode=s["dpi_mode"],
                                                    assumed_page_size=s["assumed_page_size"])
            rgb, _ = psp.crop_to_page_against_dark_surround(rgb, lambda *a: None)
        else:
            import fitz
            page = fitz.open(path)[ref]
            infos = page.get_image_info()
            dpi = 300
            if infos:
                big = max(infos, key=lambda i: i["width"] * i["height"])
                bw = big["bbox"][2] - big["bbox"][0]
                if bw > 0:
                    dpi = max(100, min(800, big["width"] / (bw / 72.0)))
            pix = page.get_pixmap(dpi=int(round(dpi)))
            rgb = np.frombuffer(pix.samples, np.uint8).reshape(pix.height, pix.width, pix.n)[:, :, :3].copy()
        layer = psp.compute_mono_image_layer(rgb, dpi, s["do_deskew"], s["deskew_lo"], s["deskew_hi"],
                                             lambda *a: None)
        bilevel = layer["bilevel"]
    layer = {"bilevel": bilevel, "ink_density": float((bilevel == 0).mean())}
    psp.apply_despeckle_to_layer(layer, s.get("despeckle_max_px", 0.0), lambda *a: None,
                                 near_text_max_px=s.get("near_text_max_px", 10.0))
    Image.fromarray(layer["bilevel"]).convert("1").save(out_path, format="TIFF", compression="group4")
    return out_path


def _encode(paths, workdir, jb, tag):
    """(bytes, seconds) for one JBIG2 chunk of these pages."""
    tags = [os.path.splitext(os.path.basename(p))[0] for p in paths]
    t = time.time()
    res = psp._run_jbig2_once(paths, tags, workdir, tag, jb)
    secs = time.time() - t
    size = sum(len(r[0]) for r in res) + (len(res[0][1]) if res[0][1] else 0)
    for f in glob.glob(os.path.join(workdir, tag + "*")):
        try:
            os.remove(f)
        except OSError:
            pass
    return size, secs


def analyze(input_path, recursive, page_range, settings, progress=None, cancel_event=None, max_workers=None):
    """Runs the test and returns the result dict for the GUI dialog."""
    def report(done, total, msg):
        if progress:
            progress(done, total, msg)

    def check():
        if cancel_event is not None and cancel_event.is_set():
            raise Cancelled()

    label, kind, path, refs = _book_pages(input_path, recursive, page_range)
    n_pages = len(refs)
    k = min(SAMPLE_PAGES, n_pages)
    k -= k % 2
    if k < 4:
        raise ValueError("This book is too short to be worth testing -- every setting gives the same result.")
    picks = [refs[int(i * (n_pages - 1) / max(1, k - 1))] for i in range(k)]
    jb = psp.require_jbig2()

    with tempfile.TemporaryDirectory() as workdir:
        # 1. quick black-and-white versions of the sample pages, in parallel
        tasks = [(kind, path, ref, os.path.join(workdir, f"s{i:03d}.tif"), settings) for i, ref in enumerate(picks)]
        workers = max_workers or max(1, min(len(tasks), os.cpu_count() or 2))
        report(0, len(tasks) + 3, f"Converting {len(tasks)} sample pages on {workers} workers, the same way a real "
                                  f"run would -- each page takes a while, the first ones usually finish within "
                                  f"20-40 s...")
        started = time.time()
        pool = multiprocessing.get_context("spawn").Pool(processes=workers)
        paths = []
        try:
            pending = [pool.apply_async(_binarize_sample_page, (t,)) for t in tasks]
            while pending:
                check()
                done = [a for a in pending if a.ready()]
                if not done:
                    time.sleep(0.2)
                    continue
                for a in done:
                    pending.remove(a)
                    got = a.get()
                    if got:
                        paths.append(got)
                report(len(paths), len(tasks) + 3,
                       f"Converted {len(paths)} of {len(tasks)} sample pages -- "
                       f"{_eta_text(started, len(paths), len(tasks))} for this step, then a few encoding tests "
                       f"(usually 10-60 s).")
            pool.close()
        except BaseException:
            pool.terminate()
            raise
        finally:
            pool.join()
        paths.sort()
        k = len(paths) - len(paths) % 2
        if k < 4:
            raise ValueError("Couldn't prepare enough sample pages to test.")
        paths = paths[:k]
        half = k // 2
        a_pages, b_pages = paths[:half], paths[half:]

        # 2. encoding tests
        check()
        report(len(tasks), len(tasks) + 3, f"Encoding test 1 of 3: {half} pages sharing one dictionary...")
        size_a, t_a = _encode(a_pages, workdir, jb, "ta")
        per_page = t_a / half
        noisy = per_page > SLOW_SECONDS_PER_PAGE
        if noisy:
            # Bigger chunks will only be slower here; measure SMALLER ones instead.
            check()
            report(len(tasks) + 1, len(tasks) + 3, f"This book encodes slowly ({per_page:.1f} s per page) -- "
                                                   f"testing smaller chunks instead...")
            q = half // 2
            s1, t1 = _encode(a_pages[:q], workdir, jb, "tq1")
            check()
            s2, t2 = _encode(a_pages[q:], workdir, jb, "tq2")
            small_size, small_t, big_size, big_t, base_chunk = s1 + s2, t1 + t2, size_a, t_a, q
            sample_pages_used = half
        else:
            check()
            report(len(tasks) + 1, len(tasks) + 3, f"Encoding test 2 of 3: another {half} pages sharing one "
                                                   f"dictionary (the first took {t_a:.0f} s)...")
            size_b, t_b = _encode(b_pages, workdir, jb, "tb")
            check()
            report(len(tasks) + 2, len(tasks) + 3, f"Encoding test 3 of 3: all {k} pages in one dictionary "
                                                   f"(roughly {t_a + t_b:.0f}-{2 * (t_a + t_b):.0f} s)...")
            size_m, t_m = _encode(paths, workdir, jb, "tm")
            small_size, small_t, big_size, big_t, base_chunk = size_a + size_b, t_a + t_b, size_m, t_m, half
            sample_pages_used = k

    # 3. per-doubling behaviour of THIS book, projected to the whole book
    size_factor = max(0.3, min(1.2, big_size / small_size))    # size per page, per doubling of chunk size
    time_factor = max(0.5, min(8.0, big_t / max(1e-3, small_t)))
    size_per_page = small_size / sample_pages_used               # at chunk size base_chunk
    secs_per_page = small_t / sample_pages_used

    ls, lt = math.log(size_factor), math.log(time_factor)
    size_corr = NOISY_CORRECTION if noisy else SIZE_CORRECTION
    time_corr = NOISY_CORRECTION if noisy else TIME_CORRECTION

    def project(chunk):
        """(bytes, seconds, (bytes_lo, bytes_hi), (secs_lo, secs_hi)) for the whole book."""
        chunk = max(1, min(chunk, n_pages))
        d = math.log2(chunk / base_chunk)
        b = [n_pages * size_per_page * math.exp(ls * d * c) for c in size_corr]
        t = [n_pages * secs_per_page * math.exp(lt * d * c) for c in time_corr]
        return b[1], t[1], (min(b), max(b)), (min(t), max(t))

    one = psp._balanced_batch_size(n_pages, psp.JBIG2_MAX_BATCH_SIZE)
    options = [("one", "One dictionary per book", one)]
    for c in (240, 120, 60, 30, 20):
        if c < n_pages:
            options.append((f"chunks{c}", f"Chunks of {c} pages", c))
    rows = []
    for key, title, chunk in options:
        size, secs, size_rng, secs_rng = project(chunk)
        rows.append({"key": key, "title": title, "chunk": chunk, "bytes": size, "seconds": secs,
                     "bytes_range": size_rng, "seconds_range": secs_rng})

    std = next((r for r in rows if r["chunk"] == 60), rows[-1])
    one_row = rows[0]
    saving = 1 - one_row["bytes"] / std["bytes"] if std["bytes"] else 0.0
    extra = one_row["seconds"] - std["seconds"]
    if noisy:
        best = min(rows, key=lambda r: (r["seconds"], r["bytes"]))
        why = ("This book encodes slowly ({:.1f} s per page even in small chunks): its letters rarely match "
               "each other exactly (typical of photographed or grainy scans), so bigger dictionaries save "
               "almost nothing and take much longer. Smaller chunks are fastest at practically the same "
               "size.").format(per_page)
    elif saving >= MIN_WORTHWHILE_SAVING and (one_row["seconds"] <= MAX_TIME_FACTOR * std["seconds"]
                                              or extra <= MAX_EXTRA_SECONDS):
        best = one_row
        why = ("One dictionary makes the text about {:.0%} smaller than 60-page chunks ({:.1f} MB less) for "
               "about {} more encoding time.").format(saving, (std["bytes"] - one_row["bytes"]) / 1e6,
                                                     _fmt_time(max(0, extra)))
    else:
        best = std
        why = ("One dictionary would save only {:.0%} here, or cost too much time ({} more), so 60-page "
               "chunks are the better trade.").format(max(0, saving), _fmt_time(max(0, extra)))
    return {"book_label": label, "n_pages": n_pages, "sample_pages": sample_pages_used, "noisy": noisy,
            "rows": rows, "recommended": best["key"], "why": why, "seconds_per_page": per_page}


def _fmt_time(secs):
    if secs < 90:
        return f"{max(1, round(secs))} s"
    if secs < 90 * 60:
        return f"{secs / 60:.0f} min"
    return f"{secs / 3600:.1f} h"
