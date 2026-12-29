#!/usr/bin/env python3
"""
hybrid_advisor.py -- "Analyze & recommend" for the Hybrid tab.

Recommends picture (photo-region) settings for a hybrid conversion and
projects the output file size for a few routes, by measuring a sample of
the actual book instead of guessing:

  1. Sample pages, stratified by how much image data each page holds (file
     size for an image folder, embedded-image bytes for a PDF), so the few
     picture-heavy pages are well represented without letting them skew
     the whole-book projection.
  2. Run the real hybrid segmentation (process_scanned_pdf's own
     compute_hybrid_* functions, with the user's own settings) on each
     sampled page -- in parallel worker processes -- with downscaling OFF,
     so every picture region comes back at its full native resolution.
  3. Measure each picture's halftone screen (the printer's dot pattern)
     with an FFT. A printed halftone carries no real detail finer than its
     own screen, so the screen frequency (lines per inch) is the natural
     target resolution: at ~1 output pixel per halftone cell the dots
     average out cleanly, while real detail is kept. Pictures with no
     screen (photographs, engravings, already-descreened scans) fall back
     to a detail test: the lowest resolution a busy crop survives a
     down-and-back-up round trip at.
  4. Trial-encode the sampled pictures (and the sampled pages' text, via
     JBIG2) for each route and extrapolate per stratum to the whole book.

No part of this needs anything beyond measurements and fixed rules -- the
one judgment call (which look is acceptable) is left to the user, who sees
the same zoomed crop rendered by each route and picks one.

Only image folders and PDFs are analyzed; DjVu input keeps its own
pre-separated (already low-resolution) background layer, which this kind
of analysis doesn't apply to.
"""
import os
import io
import math
import random
import tempfile
import threading
import multiprocessing
import time

import numpy as np
import cv2
import pikepdf
from PIL import Image

import process_scanned_pdf as psp

Image.MAX_IMAGE_PIXELS = None

# Pages analyzed per stratum: (top share of pages by image bytes, sample count).
# The rest of the pages form the last stratum.
STRATA = ((0.10, 5), (0.20, 4))
REST_SAMPLES = 3

SCREEN_MIN_LPI, SCREEN_MAX_LPI = 60.0, 220.0
SCREEN_PROMINENCE = 12.0      # FFT peak vs. median of its frequency band
DETAIL_PSNR_DB = 35.0         # detail fallback: round trip must stay above this
PER_PAGE_OVERHEAD = {"create": 11_000, "keep": 9_000, "none": 1_500}  # bytes/page, approx.

PREVIEW_INCHES = 1.5          # side of each sample window, in inches of the page
N_SAMPLES = 5                 # sample windows offered in the comparison dropdown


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


# ---------------------------------------------------------------------------
# Input discovery and sampling
# ---------------------------------------------------------------------------

def first_book(input_path, recursive):
    """(kind, path, label) of the first book the GUI would process for this
    input -- the same order the GUI's own job list uses -- or None."""
    if os.path.isdir(input_path):
        walk = os.walk(input_path) if recursive else [(input_path, [], None)]
        for dirpath, dirnames, _ in walk:
            if recursive:
                dirnames.sort()
            if psp.find_image_files(dirpath):
                return "image_dir", dirpath, os.path.basename(dirpath.rstrip(os.sep)) or dirpath
            pdfs = sorted(f for f in os.listdir(dirpath)
                          if f.lower().endswith(".pdf") and not f.lower().endswith("_processed.pdf"))
            if pdfs:
                return "pdf", os.path.join(dirpath, pdfs[0]), pdfs[0]
        return None
    if psp._is_djvu_file(input_path):
        return "djvu", input_path, os.path.basename(input_path)
    if input_path.lower().endswith(".pdf"):
        return "pdf", input_path, os.path.basename(input_path)
    return None


def count_pages(input_path, recursive):
    """(kind, label, number of pages) of the book the analysis would look at, or None. Quick:
    a folder listing or a PDF's page count. For the GUI's "which pages?" question."""
    book = first_book(input_path, recursive)
    if book is None or book[0] == "djvu":
        return None
    kind, path, label = book
    try:
        n = len(psp.find_image_files(path)) if kind == "image_dir" else len(pikepdf.open(path).pages)
    except Exception:
        return None
    return kind, label, n


def _page_weights(kind, path):
    """Per-page proxy for how much image data a page holds."""
    if kind == "image_dir":
        files = psp.find_image_files(path)
        return files, [os.path.getsize(f) for f in files]
    pdf = pikepdf.open(path)
    weights = []
    for page in pdf.pages:
        total = 0
        try:
            for _name, obj in page.images.items():
                total += len(obj.read_raw_bytes())
        except Exception:
            pass
        weights.append(total)
    return list(range(len(pdf.pages))), weights


def plan_sample(kind, path, page_range=None, keep_covers=False):
    """Stratified page sample. Returns dict with the page list, the chosen
    sample (index, stratum), stratum sizes and cover indices."""
    refs, weights = _page_weights(kind, path)
    idx = list(range(len(refs)))
    if page_range is not None:
        idx = idx[page_range.start:page_range.stop]
    covers = set()
    if keep_covers and len(idx) >= 2:
        covers = {idx[0], idx[-1]}
    body = [i for i in idx if i not in covers]
    body_sorted = sorted(body, key=lambda i: -weights[i])
    strata, start = [], 0
    for share, n in STRATA:
        size = max(1, int(round(len(body_sorted) * share))) if body_sorted else 0
        strata.append((body_sorted[start:start + size], n))
        start += size
    strata.append((body_sorted[start:], REST_SAMPLES))
    sample, stratum_sizes, stratum_members = [], [], []
    for s, (members, n) in enumerate(strata):
        stratum_sizes.append(len(members))
        stratum_members.append(members)
        if not members:
            continue
        n = min(n, len(members))
        picks = [members[int(k * (len(members) - 1) / max(1, n - 1))] for k in range(n)] if n > 1 \
            else [members[len(members) // 2]]
        for p in dict.fromkeys(picks):
            sample.append((p, s))
    return {"refs": refs, "pages": idx, "covers": sorted(covers), "sample": sample,
            "stratum_sizes": stratum_sizes, "stratum_members": stratum_members, "weights": weights}


# ---------------------------------------------------------------------------
# Per-page worker (runs in a separate process)
# ---------------------------------------------------------------------------

def _quiet(*_a, **_k):
    pass


def _decode_photo(entry):
    if entry.get("data") is not None:
        buf = np.frombuffer(entry["data"], np.uint8)
        arr = cv2.imdecode(buf, cv2.IMREAD_UNCHANGED)
        if arr is None:  # JPEG2000 or anything cv2 can't read
            arr = np.array(Image.open(io.BytesIO(entry["data"])))
        elif arr.ndim == 3:
            arr = cv2.cvtColor(arr, cv2.COLOR_BGR2RGB)
        return arr
    if entry.get("tiff_path"):
        return np.array(Image.open(entry["tiff_path"]))
    return None


def analyze_page(task):
    """Runs the real hybrid segmentation on one page with downscaling and
    photo adjustments OFF, and returns the picture regions at native
    resolution, unadjusted and lossless (read back from the pipeline's own
    scratch TIFFs), plus the page's text stencil (bit-packed). Each route
    then repeats the pipeline's own order on them -- downscale, then
    adjust (greyscale/auto-levels), then encode once: verified directly
    that adjusting at native resolution first, or passing the pictures
    through an intermediate JPEG, inflated projected picture bytes by
    ~22% against the real output."""
    s = task["settings"]
    kind, ref, index = task["kind"], task["ref"], task["index"]
    out = {"index": index, "photos": [], "bilevel": None, "fixed_bytes": 0}
    common = dict(convert_grayscale=False, auto_levels=False)
    with tempfile.TemporaryDirectory() as workdir:
        scratch = os.path.join(workdir, "img")
        os.makedirs(scratch)
        tag = f"adv{index:05d}"
        if kind == "image_dir":
            rgb, dpi, page_w_pt, _ = psp.load_image_frame(Image.open(ref), dpi_mode=s["dpi_mode"],
                                                          assumed_page_size=s["assumed_page_size"])
            if task.get("cover"):
                import zlib
                out["fixed_bytes"] = len(zlib.compress(rgb.tobytes(), 6))
                return out
            orig_w = rgb.shape[1]
            rgb, _ = psp.crop_to_page_against_dark_surround(rgb, _quiet)
            page_w_pt *= rgb.shape[1] / orig_w
            if psp.is_pure_image_page(rgb):
                layer = psp.build_pure_image_page_layer(
                    rgb, dpi, False, 300, "jpg", 100, workdir, tag, _quiet, **common)
                if layer.get("copy_as_is") == "photo":
                    out["photos"].append({"arr": _decode_photo({"data": layer["photo_data"]}), "dpi": dpi})
                else:
                    import zlib
                    embed = layer.get("adjusted_rgb", rgb)
                    out["fixed_bytes"] = len(zlib.compress(embed.tobytes(), 6))
                return out
            layer = psp.compute_hybrid_layers_from_rgb(
                rgb, dpi, s["do_deskew"], s["deskew_lo"], s["deskew_hi"], False, 300, "jpg", 100,
                workdir, tag, _quiet, messy=s["messy"], jbig2_encoder_path=s["jbig2_path"],
                image_scratch_dir=scratch, **common)
            # One scratch TIFF per kept photo layer, named <tag>_photo<i>, in layer order.
            tiffs = sorted((f for f in os.listdir(scratch) if f.startswith(f"{tag}_photo")),
                           key=lambda f: int(f[len(f"{tag}_photo"):].split(".")[0]))
            for f, _ph in zip(tiffs, layer.get("photo_layers") or []):
                out["photos"].append({"arr": np.array(Image.open(os.path.join(scratch, f))), "dpi": dpi})
        else:  # pdf
            pdf = pikepdf.open(ref)
            page = pdf.pages[index]
            if task.get("cover"):
                out["fixed_bytes"] = sum(len(o.read_raw_bytes()) for _n, o in page.images.items())
                return out
            layer = psp.compute_hybrid_pdf_layer(
                page, s["do_deskew"], s["deskew_lo"], s["deskew_hi"], False, 300, "jpg", 100,
                workdir, tag, _quiet, messy=s["messy"], jbig2_encoder_path=s["jbig2_path"],
                use_top_layer=s["use_top_layer"], image_scratch_dir=scratch, **common)
            if layer is None or layer.get("copy_as_is"):
                out["fixed_bytes"] = sum(len(o.read_raw_bytes()) for _n, o in page.images.items())
                return out
            for ph in layer.get("photo_layers") or []:
                arr = _decode_photo(ph)
                bx0, _, bx1, _ = ph.get("bbox", (0, 0, 0, 0))
                if arr is not None and bx1 > bx0:
                    out["photos"].append({"arr": arr, "dpi": arr.shape[1] / ((bx1 - bx0) / 72.0)})
        bilevel = layer.get("bilevel")
        if bilevel is not None:
            ink = bilevel == 0
            out["bilevel"] = (np.packbits(ink, axis=None), ink.shape)
    return out


# ---------------------------------------------------------------------------
# Measurements
# ---------------------------------------------------------------------------

def _gray(arr):
    return cv2.cvtColor(arr, cv2.COLOR_RGB2GRAY) if arr.ndim == 3 else arr


def _busiest_windows(gray, size, count):
    """Top-left corners of the `count` windows of side `size` with the most
    local contrast (std), scanning at half-window steps."""
    h, w = gray.shape
    cands = []
    step = max(1, size // 2)
    for y in range(0, max(1, h - size + 1), step):
        for x in range(0, max(1, w - size + 1), step):
            cands.append((float(gray[y:y + size, x:x + size].std()), y, x))
    cands.sort(reverse=True)
    return [(y, x) for _s, y, x in cands[:count]]


def measure_screen_lpi(arr, dpi):
    """Halftone screen frequency (lines/inch) of a picture, or None when no
    clear periodic dot pattern is found. Radial FFT peak within 60-220 lpi
    (and below Nyquist), accepted when it stands out >= SCREEN_PROMINENCE x
    above the median of that frequency band in most of the busy windows."""
    gray = _gray(arr).astype(np.float32)
    size = 512
    if min(gray.shape) < 256:
        return None
    size = min(size, 1 << int(math.log2(min(gray.shape))))
    f_lo, f_hi = SCREEN_MIN_LPI / dpi, min(0.48, SCREEN_MAX_LPI / dpi)
    if f_lo >= f_hi:
        return None  # resolution too low to even carry a halftone screen
    hann = np.outer(np.hanning(size), np.hanning(size)).astype(np.float32)
    yy, xx = np.mgrid[-size // 2:size // 2, -size // 2:size // 2]
    r = np.hypot(yy, xx) / size
    band = (r >= f_lo) & (r <= f_hi)
    found, windows = [], _busiest_windows(gray, size, 4)
    for y, x in windows:
        win = gray[y:y + size, x:x + size]
        if win.std() < 8:
            continue
        mag = np.abs(np.fft.fftshift(np.fft.fft2((win - win.mean()) * hann)))
        vals = mag[band]
        k = int(np.argmax(vals))
        prominence = vals[k] / max(1e-6, float(np.median(vals)))
        if prominence >= SCREEN_PROMINENCE:
            found.append(float(r[band][k] * dpi))
    if windows and len(found) * 2 >= len(windows):
        return float(np.median(found))
    return None


def detail_dpi(arr, dpi, candidates=(150, 200, 250, 300, 400, 500, 600)):
    """Lowest candidate resolution at which the busiest window of a picture
    survives a down-and-back-up round trip at >= DETAIL_PSNR_DB -- the
    fallback when a picture has no halftone screen to measure."""
    gray = _gray(arr)
    size = int(min(min(gray.shape), dpi))  # ~1 inch
    if size < 64:
        return None
    (y, x), = _busiest_windows(gray, size, 1)
    win = gray[y:y + size, x:x + size].astype(np.float32)
    for c in candidates:
        if c >= dpi * 0.95:
            break
        s = c / dpi
        small = cv2.resize(win, (max(1, round(size * s)), max(1, round(size * s))), interpolation=cv2.INTER_AREA)
        back = cv2.resize(small, (size, size), interpolation=cv2.INTER_CUBIC)
        mse = float(np.mean((back - win) ** 2))
        psnr = 99.0 if mse <= 1e-9 else 10 * math.log10(255.0 ** 2 / mse)
        if psnr >= DETAIL_PSNR_DB:
            return float(c)
    return None


def pick_sample_windows(photos, inches=PREVIEW_INCHES, count=N_SAMPLES):
    """Up to `count` square windows (about `inches` of the page each) of
    different kinds, taken from different pictures where possible, so the
    comparison isn't judged on one picture alone:
      Finest detail    -- most fine structure (where resolution loss shows first)
      Dark tones       -- darkest content (where JPEG noise/blockiness shows)
      Smooth midtones  -- flat mid-grey areas (where banding/blocking shows)
      Highest contrast -- hard black/white edges (where ringing shows)
      Typical          -- median amount of detail
    Returns [(label, page_index, photo, (y, x, size)), ...]."""
    # Pictures under ~3/4 inch on a side (decorative rules, ornaments, thin
    # strips the segmentation calls "pictures") make poor samples -- used
    # only when a book has nothing bigger.
    big = [(pg, ph) for pg, ph in photos if min(ph["arr"].shape[:2]) >= 0.75 * ph["dpi"]]
    cands = []
    for pi, (page_index, ph) in enumerate(big or photos):
        gray = _gray(ph["arr"])
        size = int(min(min(gray.shape), round(ph["dpi"] * inches)))
        if size < 32:
            continue
        f = max(1, size // 64)  # features on a reduced copy: the window is ~64 px there
        small = cv2.resize(gray, (max(1, gray.shape[1] // f), max(1, gray.shape[0] // f)),
                           interpolation=cv2.INTER_AREA).astype(np.float32)
        lap = np.abs(cv2.Laplacian(small, cv2.CV_32F))
        ws = max(1, size // f)
        step = max(1, ws // 2)
        for sy in range(0, max(1, small.shape[0] - ws + 1), step):
            for sx in range(0, max(1, small.shape[1] - ws + 1), step):
                w = small[sy:sy + ws, sx:sx + ws]
                mean, std = float(w.mean()), float(w.std())
                if mean > 225 and std < 12:
                    continue  # blank paper
                cands.append({"pi": pi, "page": page_index, "ph": ph, "y": sy * f, "x": sx * f, "size": size,
                              "mean": mean, "std": std, "detail": float(lap[sy:sy + ws, sx:sx + ws].mean()),
                              "mid": float(((w >= 50) & (w <= 205)).mean())})
    if not cands:
        return []
    details = sorted(c["detail"] for c in cands)
    median_detail = details[len(details) // 2]
    criteria = (
        ("Finest detail", lambda c: -c["detail"]),
        ("Dark tones", lambda c: c["mean"] if c["std"] > 4 else 1e9),
        ("Smooth midtones", lambda c: c["detail"] if c["mid"] >= 0.5 else 1e9),
        ("Highest contrast", lambda c: -c["std"]),
        ("Typical", lambda c: abs(c["detail"] - median_detail)),
    )
    chosen = []

    def overlaps(a, b):
        return (a["pi"] == b["pi"] and abs(a["x"] - b["x"]) < a["size"] and abs(a["y"] - b["y"]) < a["size"])

    for label, key in criteria[:count]:
        ranked = sorted(cands, key=key)
        used_pics = {c["pi"] for _l, c in chosen}
        pick = next((c for c in ranked if c["pi"] not in used_pics), None) \
            or next((c for c in ranked if not any(overlaps(c, o) for _l, o in chosen)), None)
        if pick is not None:
            chosen.append((label, pick))
    return [(label, c["page"], c["ph"], (c["y"], c["x"], c["size"])) for label, c in chosen]


# ---------------------------------------------------------------------------
# Routes, encoding and projection
# ---------------------------------------------------------------------------

def _round25(v):
    return float(max(25, int(round(v / 25.0)) * 25))


def _apply_route(arr, dpi, route, adjust):
    """The pipeline's own order: downscale, then photo adjustments."""
    if route["do_downscale"]:
        if route["mode"] == "percent":
            arr = psp.maybe_downsample(arr, current_dpi=dpi, target_percent=route["percent"])
        else:
            arr = psp.maybe_downsample(arr, current_dpi=dpi, target_dpi=route["dpi"])
    return psp.apply_photo_adjustments(arr, **adjust)


def _encode(arr, route, workdir, tag):
    param = psp.quality_to_encoder_params(route["quality"], route["format"])
    if route["format"] == "jpg":
        return psp.encode_jpeg(arr, workdir, tag, int(round(param)))
    return psp.encode_jp2(arr, workdir, tag, param)


def _roundtrip(arr, route, workdir, tag):
    data = _encode(arr, route, workdir, tag)
    if route["format"] == "jpg":
        dec = cv2.imdecode(np.frombuffer(data, np.uint8), cv2.IMREAD_UNCHANGED)
        if dec is not None and dec.ndim == 3:
            dec = cv2.cvtColor(dec, cv2.COLOR_BGR2RGB)
        return dec
    return np.array(Image.open(io.BytesIO(data)))


def make_routes(screen_lpi, detail, native_dpi, current):
    """The three recommended routes (+ the user's current settings)."""
    routes = []
    if screen_lpi:
        dpis = (_round25(screen_lpi * 0.85), _round25(screen_lpi), _round25(screen_lpi * 1.35))
    elif detail:
        ladder = [150.0, 200.0, 250.0, 300.0, 400.0, 500.0, 600.0]
        i = ladder.index(detail) if detail in ladder else 0
        dpis = (ladder[max(0, i - 1)], ladder[i], ladder[min(len(ladder) - 1, i + 1)])
    else:
        dpis = (150.0, 200.0, 300.0)
    specs = (("compact", "Compact", 6), ("balanced", "Balanced (recommended)", 7), ("detail", "High detail", 8))
    for (key, title, q), d in zip(specs, dpis):
        d = min(d, native_dpi)
        routes.append({"key": key, "title": title, "format": "jpg", "quality": q,
                       "do_downscale": d < native_dpi * 0.95, "mode": "dpi", "dpi": d, "percent": None})
    cur = dict(current)
    cur.update(key="current", title="Your current settings")
    routes.append(cur)
    return routes


def route_settings_text(route, native_dpi):
    fmt = "JPEG" if route["format"] == "jpg" else "JPEG 2000"
    if not route["do_downscale"]:
        size = f"no downscale ({native_dpi:.0f} dpi)"
    elif route["mode"] == "percent":
        size = f"{route['percent']:.0f}% (~{native_dpi * route['percent'] / 100:.0f} dpi)"
    else:
        size = f"{route['dpi']:.0f} dpi"
    return f"{size}, {fmt} quality {route['quality']}"


def analyze(input_path, recursive, page_range, settings, progress=None, cancel_event=None,
            max_workers=None, sample_mode="variety", sample_arg=None):
    """Full analysis. `settings` holds the Hybrid tab's settings (see the GUI's
    _collect_params). `progress(done, total, message)` is called from this
    thread. Returns a result dict for the GUI's recommendation dialog.

    sample_mode (user, 2026-11-15: the full analysis took 8 minutes on Tarot Vol.1):
      "variety" -- the pages chosen for how much they differ (the stratified sample the size
                   projection rests on), the comparison windows taken from them: as always
      "page"    -- only page number `sample_arg` (1-based): the comparison and projected sizes
                   for that page alone, within seconds
      "random"  -- `sample_arg` pages drawn at random from the picture-heavier half of the book
    With "page"/"random" the whole-book sizes are rougher (one price per byte of page images,
    from the few pages looked at); the pictures to compare are what matters there."""
    def report(done, total, msg):
        if progress:
            progress(done, total, msg)

    def check():
        if cancel_event is not None and cancel_event.is_set():
            raise Cancelled()

    book = first_book(input_path, recursive)
    if book is None:
        raise ValueError("No image folder or PDF found at this path.")
    kind, path, label = book
    if kind == "djvu":
        raise ValueError("DjVu input isn't supported by the analyzer (its background layer is "
                         "already stored at low resolution, so there's nothing to recommend here).")

    report(0, 1, "Planning the page sample...")
    plan = plan_sample(kind, path, page_range, settings["keep_covers"])
    if not plan["sample"]:
        raise ValueError("No pages to analyze in this book (check the page range).")
    if sample_mode in ("page", "random"):
        pages = plan["pages"]
        if sample_mode == "page":
            ix = int(sample_arg) - 1
            if ix not in pages:
                raise ValueError(f"Page {sample_arg} isn't in this book's page range "
                                 f"(pages {pages[0] + 1} to {pages[-1] + 1}).")
            picks = [ix]
        else:
            k = max(1, min(int(sample_arg or 3), len(pages)))
            heavy = sorted(pages, key=lambda i: -plan["weights"][i])[:max(k, (len(pages) + 1) // 2)]
            picks = sorted(random.sample(heavy, k))
        plan["sample"] = [(i, 0) for i in picks]
        plan["covers"] = []

    try:
        jbig2_path = psp.require_jbig2()
    except BaseException:
        jbig2_path = None
    if kind == "pdf":
        # JBIG2-compressed PDF images need jbig2dec to decode; locating it
        # also puts it on PATH, which the worker processes inherit.
        try:
            psp.require_jbig2dec()
        except BaseException:
            pass
    worker_settings = dict(settings, jbig2_path=jbig2_path)
    tasks = [{"kind": kind, "ref": plan["refs"][i] if kind == "image_dir" else path, "index": i,
              "settings": worker_settings} for i, _s in plan["sample"]]
    for c in plan["covers"]:
        tasks.append({"kind": kind, "ref": plan["refs"][c] if kind == "image_dir" else path, "index": c,
                      "settings": worker_settings, "cover": True})

    results = {}
    total = len(tasks)
    workers = max_workers or max(1, min(total, os.cpu_count() or 2))
    report(0, total, f"Analyzing {len(plan['sample'])} sample page(s) on {workers} workers (finding the pictures "
                     f"on each page) -- each page takes a while, the first ones usually finish within 20-40 s...")
    started = time.time()
    # multiprocessing.Pool, not concurrent.futures: Pool.terminate() kills the
    # worker processes outright, so Cancel takes effect within a fraction of
    # a second instead of waiting for pages already in progress (each can
    # take 15-25 s at 700 dpi) -- their results would be discarded anyway.
    pool = multiprocessing.get_context("spawn").Pool(processes=workers)
    try:
        pending = {pool.apply_async(analyze_page, (t,)): t for t in tasks}
        done = 0
        while pending:
            check()
            finished = [a for a in pending if a.ready()]
            if not finished:
                time.sleep(0.2)
                continue
            for a in finished:
                t = pending.pop(a)
                try:
                    res = a.get()
                except Exception as e:
                    res = {"index": t["index"], "photos": [], "bilevel": None, "fixed_bytes": 0, "error": str(e)}
                results[(t["index"], bool(t.get("cover")))] = res
                done += 1
                report(done, total, f"Analyzed {done} of {total} sample pages -- "
                                    f"{_eta_text(started, done, total)} for this step, then about 10-30 s of "
                                    f"trial compression.")
        pool.close()
    except BaseException:
        pool.terminate()
        raise
    finally:
        pool.join()
    check()

    sampled_results = [res for (i, cov), res in results.items() if not cov]
    if sampled_results and all(res.get("error") for res in sampled_results):
        raise ValueError("None of the sampled pages could be analyzed. First error:\n"
                         + sampled_results[0]["error"])

    # --- measurements over all sampled pictures ---
    report(total, total, "Measuring the halftone screens and trial-compressing the sampled pictures at each "
                         "setting (usually 10-30 s)...")
    photos = [(res["index"], ph) for (i, cov), res in results.items() if not cov for ph in res["photos"]]
    if sample_mode != "variety" and not photos:
        which = (f"page {int(sample_arg)}" if sample_mode == "page"
                 else "page(s) " + ", ".join(str(i + 1) for i, _s in plan["sample"]))
        raise ValueError(f"No picture was found on {which}, so there is nothing to compare. "
                         f"Choose a page that has a picture on it.")
    photo_area = sum(ph["arr"].shape[0] * ph["arr"].shape[1] for _i, ph in photos)
    screened, screen_area, details = [], 0, []
    for _i, ph in photos:
        area = ph["arr"].shape[0] * ph["arr"].shape[1]
        lpi = measure_screen_lpi(ph["arr"], ph["dpi"])
        ph["lpi"] = lpi
        if lpi:
            screened.append((lpi, area))
            screen_area += area
        else:
            d = detail_dpi(ph["arr"], ph["dpi"])
            if d:
                details.append((d, area))
    native_dpi = float(np.median([ph["dpi"] for _i, ph in photos])) if photos else 300.0
    screen_lpi = None
    if screened and screen_area * 2 >= photo_area:
        screened.sort()
        half, acc = screen_area / 2, 0
        for lpi, area in screened:
            acc += area
            if acc >= half:
                screen_lpi = lpi
                break
    detail = None
    if not screen_lpi and details:
        details.sort()
        half, acc = sum(a for _d, a in details) / 2, 0
        for d, area in details:
            acc += area
            if acc >= half:
                detail = d
                break

    routes = make_routes(screen_lpi, detail, native_dpi, settings["current_route"])
    adjust = dict(convert_grayscale=settings["convert_grayscale"], auto_levels=settings["auto_levels"],
                  black_cap=settings["black_cap"], white_cap=settings["white_cap"], gamma=settings["gamma"],
                  limit_curve=settings["limit_curve"])

    # --- projection per route ---
    n_pages = len(plan["pages"])
    sample_by_stratum = {}
    for i, s in plan["sample"]:
        sample_by_stratum.setdefault(s, []).append(i)
    with tempfile.TemporaryDirectory() as workdir:
        text_bytes = 0
        bilevels = [(i, results[(i, False)]["bilevel"]) for i, _s in plan["sample"]
                    if results.get((i, False), {}).get("bilevel") is not None]
        if bilevels:
            arrs = []
            for _i, (bits, shape) in bilevels:
                ink = np.unpackbits(bits, count=shape[0] * shape[1]).reshape(shape).astype(bool)
                arrs.append(np.where(ink, 0, 255).astype(np.uint8))
            try:
                enc = psp.encode_text_batch(arrs, [f"t{k:03d}" for k in range(len(arrs))], workdir, jbig2_path)
                seen_globals = set()
                for page_bytes, glob, *_rest in enc:
                    text_bytes += len(page_bytes)
                    if glob is not None and id(glob) not in seen_globals:
                        seen_globals.add(id(glob))
                        text_bytes += len(glob)
            except Exception:
                text_bytes = 0
            text_per_page = text_bytes / len(arrs)
        else:
            text_per_page = 0.0
        cover_bytes = sum(results.get((c, True), {}).get("fixed_bytes", 0) for c in plan["covers"])
        overhead = PER_PAGE_OVERHEAD.get(settings["ocr_mode"], 5_000) * n_pages

        for route in routes:
            check()
            per_page = {}
            for (i, cov), res in results.items():
                if cov:
                    continue
                b = res.get("fixed_bytes", 0)
                for k, ph in enumerate(res["photos"]):
                    arr = _apply_route(ph["arr"], ph["dpi"], route, adjust)
                    b += len(_encode(arr, route, workdir, f"r{i}_{k}"))
                per_page[i] = b
            # Ratio estimate per stratum: picture bytes per unit of the page's
            # image-data size (file size / embedded image bytes), times the
            # stratum's total image-data size. Verified directly on a real
            # 681-page book: page image-data size tracked real picture bytes
            # at r=0.99, and the ratio estimate landed within ~10% of the real
            # output where a plain per-stratum mean overshot by ~28% (one
            # outlier page in the large, mostly-text stratum).
            photo_total = 0.0
            if sample_mode != "variety":
                # a few pages named by the user: one price per byte of page images over the whole book
                vals = [(per_page[i], plan["weights"][i]) for i, _s in plan["sample"] if i in per_page]
                sampled_w = sum(w for _b, w in vals)
                if sampled_w > 0:
                    photo_total = sum(b for b, _w in vals) / sampled_w * sum(plan["weights"][i] for i in plan["pages"])
                elif vals:
                    photo_total = float(np.mean([b for b, _w in vals])) * n_pages
            for s, sampled in ([] if sample_mode != "variety" else sample_by_stratum.items()):
                vals = [(per_page[i], plan["weights"][i]) for i in sampled if i in per_page]
                if not vals:
                    continue
                sampled_w = sum(w for _b, w in vals)
                members_w = sum(plan["weights"][i] for i in plan["stratum_members"][s])
                if sampled_w > 0:
                    photo_total += sum(b for b, _w in vals) / sampled_w * members_w
                else:
                    photo_total += float(np.mean([b for b, _w in vals])) * plan["stratum_sizes"][s]
            route["photo_bytes"] = photo_total
            route["text_bytes"] = text_per_page * (n_pages - len(plan["covers"]))
            route["other_bytes"] = overhead + cover_bytes
            route["total_bytes"] = route["photo_bytes"] + route["text_bytes"] + route["other_bytes"]

        # --- comparison samples: a few windows of different kinds ---
        samples = []
        for sample_label, page_index, ph, (y, x, size) in pick_sample_windows(photos):
            win = np.ascontiguousarray(ph["arr"][y:y + size, x:x + size])
            arrays = {"original": psp.apply_photo_adjustments(win, convert_grayscale=adjust["convert_grayscale"])}
            for route in routes:
                small = _apply_route(win, ph["dpi"], route, adjust)
                arrays[route["key"]] = _roundtrip(small, route, workdir, f"pv_{len(samples)}_{route['key']}")
            samples.append({"label": sample_label, "page": page_index + 1, "dpi": ph["dpi"],
                            "inches": size / ph["dpi"], "arrays": arrays})

    errors = [r["error"] for r in results.values() if r.get("error")]
    return {
        "book_label": label, "kind": kind, "n_pages": n_pages, "n_sampled": len(plan["sample"]),
        "n_photos": len(photos), "native_dpi": native_dpi, "screen_lpi": screen_lpi, "detail_dpi": detail,
        "screened_frac": (screen_area / photo_area) if photo_area else 0.0,
        "routes": routes, "samples": samples, "errors": errors, "sample_mode": sample_mode,
        "reasoning": _reasoning(screen_lpi, detail, native_dpi, photos, photo_area, screen_area, len(plan["sample"]),
                                n_pages, sample_mode, [i + 1 for i, _s in plan["sample"]]),
    }


def _reasoning(screen_lpi, detail, native_dpi, photos, photo_area, screen_area, n_sampled, n_pages,
               sample_mode="variety", sample_pages=()):
    if sample_mode == "variety":
        lines = [f"Analyzed {n_sampled} of {n_pages} pages (chosen to cover both picture-heavy and text-only "
                 f"pages) and found {len(photos)} picture region(s), scanned at about {native_dpi:.0f} dpi."]
    else:
        which = ", ".join(str(p) for p in sample_pages)
        lines = [f"Analyzed {'page' if n_sampled == 1 else 'pages'} {which} of {n_pages} (picked by you) and "
                 f"found {len(photos)} picture region(s), scanned at about {native_dpi:.0f} dpi.",
                 "The projected whole-book sizes are rough with so few pages: they only assume the rest of "
                 "the book's pictures cost the same per byte of page image. Use the previews to judge the "
                 "look; for sizes, run the full analysis."]
    if not photos:
        lines.append("No picture regions were found on the sampled pages, so the picture settings barely "
                     "matter for this book -- the projected sizes are almost all text.")
        return "\n\n".join(lines)
    if screen_lpi:
        lines.append(f"The pictures are printed with a halftone dot screen of about {screen_lpi:.0f} lines "
                     f"per inch ({screen_area / photo_area:.0%} of the picture area). A printed halftone can't "
                     f"hold detail finer than its own screen, so storing pictures at about {_round25(screen_lpi):.0f} "
                     f"dpi keeps all their real detail while averaging the dots away -- above that you're mostly "
                     f"storing the dot pattern itself, which is expensive to compress and can show up as moire.")
    elif detail:
        lines.append(f"No regular halftone dot screen was found (photographs, engravings or already-smoothed "
                     f"scans). Instead, the busiest picture detail was tested at several resolutions: it holds "
                     f"up down to about {detail:.0f} dpi, so that's the recommended resolution.")
    else:
        lines.append("Neither a halftone screen nor a clear detail limit could be measured, so general-purpose "
                     "resolutions are suggested.")
    lines.append("Projected sizes are extrapolated from the sample and are typically within about 10-20% of the "
                 "real result. Compare the previews -- the dropdown switches between sample areas of different "
                 "kinds (fine detail, dark tones, smooth tones, hard edges, typical), and clicking a preview "
                 "zooms all of them to the same spot at 1:1 -- and pick the route whose look you're happy with.")
    return "\n\n".join(lines)
