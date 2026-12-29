#!/usr/bin/env python3
"""
GUI front-end for process_scanned_pdf.py.

Two tabs (Monochrome / Hybrid) mirror the two output modes the underlying
script supports. Every option that script's interactive CLI would ask as a
question is a field here instead, with the same defaults. This file is a
thin wrapper: all actual scanning/encoding logic lives in
process_scanned_pdf.py, imported as a module (must be in the same folder,
or importable on sys.path).

Run with:  python3 process_scanned_pdf_gui.py
"""
import os
import re
import statistics
import sys
import queue
import shutil
import builtins
import threading
import traceback
import subprocess
import configparser
import contextlib
import time
import multiprocessing
from concurrent.futures import ProcessPoolExecutor, FIRST_COMPLETED, wait as futures_wait
from datetime import datetime

import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import tkinter.font as tkfont

# Everything this window needs sits in Main_App_files, beside this file (2026-11-14 layout).
APP_FILES_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "Main_App_files")
sys.path.insert(0, APP_FILES_DIR)
import process_scanned_pdf as psp

CONFIG_PATH = os.path.join(APP_FILES_DIR, "config.ini")

# "Empty pages" pulldown (user, 2026-10-25): code <-> what the box shows
BLANK_PAGES_DISPLAY = {"keep": "Keep all empty pages",
                       "all": "Delete all empty pages",
                       "pagination": "Delete empty pages only where they break the page numbering"}
BLANK_PAGES_HELP = ("What happens to pages with nothing on them.\n\n"
                    "Keep all: a blank page is part of the book's typesetting (the back of a title "
                    "page, a blank before a chapter) and stays.\n\n"
                    "Delete only where they break the page numbering (default): a blank page is "
                    "deleted only when the printed page numbers show it isn't counted -- 46, 47, "
                    "blank, 48. A blank page the numbering counts (45, blank, 47) stays, and so do "
                    "blank pages where no page numbers can be read.\n\n"
                    "Delete all: every blank page is left out.\n\nThe log lists every page deleted.")


GREY_PICTURES_DISPLAY = {"auto": "Auto (4 greys if smaller, else JPEG)",
                         "4": "4 greys, dithered",
                         "8": "8 greys, dithered",
                         "jpeg": "JPEG grey"}
GREY_PICTURES_HELP = ("How a picture that holds only greys is stored.\n\n"
                      "4 greys / 8 greys, dithered: the picture is levelled (blacks black, paper white), reduced to "
                      "4 or 8 evenly spaced greys with dithering, and stored losslessly as a small palette image. "
                      "Right for engravings, woodcuts and other drawings that are almost line art: the lines stay "
                      "sharp, with no JPEG blur round them, and the file is much smaller.\n\n"
                      "JPEG grey: an ordinary JPEG (or JPEG2000, as chosen above). Right for photographs.\n\n"
                      "Auto (default): for each grey picture the app builds the 4-grey version (and the 8-grey one "
                      "if that fails) and keeps it only when the picture is mostly black and white and the "
                      "palette version is under 80% of the JPEG's size; every other picture stays JPEG. "
                      "Colour pictures are never changed.")


def grey_pictures_code(shown):
    return _code_of(GREY_PICTURES_DISPLAY, shown, "auto")


def blank_pages_code(shown):
    """The setting's code from what the box shows (or a code already)."""
    if shown in BLANK_PAGES_DISPLAY:
        return shown
    return {v: k for k, v in BLANK_PAGES_DISPLAY.items()}.get(shown, "pagination")


def blank_pages_box(parent, var):
    box = ttk.Combobox(parent, textvariable=var, state="readonly", width=52,
                       values=list(BLANK_PAGES_DISPLAY.values()))
    box.set(BLANK_PAGES_DISPLAY[blank_pages_code(var.get())])
    return box


# "Open-face scans" pulldown (was a checkbox; "Detect per book" added 2026-10-25)
SPLIT_DISPLAY = {"off": "No", "on": "Yes, split every spread", "auto": "Detect per book"}


def split_code(shown):
    """"off"/"on"/"auto" from what the box shows -- also from the old checkbox's "True"/"False"."""
    if shown in SPLIT_DISPLAY:
        return shown
    if str(shown).strip().lower() in ("true", "false"):
        return "on" if _to_bool(shown) else "off"
    return {v: k for k, v in SPLIT_DISPLAY.items()}.get(shown, "auto")


LANG_SCOPE_DISPLAY = {"book": "Per book", "page": "Per page", "word": "Per word"}
def lang_scope_code(shown):
    return next((code for code, text in LANG_SCOPE_DISPLAY.items() if text == shown), "book")


LANG_AUTO_HELP = (
    "Auto-detect: the program finds the language itself.\n\n"
    "\"Per book\": one language (or two, when a second alphabet fills a real share of the "
    "book) for the whole book, found from a few pages in its middle. Best for most books.\n\n"
    "\"Per page\": each page gets its own language. A page that has two alphabets -- a Hebrew "
    "paragraph and its Russian translation -- is read with both, and Tesseract places each "
    "word in the right one. A second alphabet needs about 15% of the page's words: a single "
    "Hebrew line or name on an English page is missed (use \"Per word\" for that). Slower: "
    "each page is looked at twice.\n\n"
    "\"Per word\": every page is read with all the languages together, and Tesseract chooses "
    "for each word -- catches even one word in another alphabet. With many languages a few "
    "words can come out in the wrong one.\n\n"
    "\"Languages in the books\": the languages that appear, as Tesseract codes joined by + "
    "(\"eng+deu+heb+rus\"; see \"Language codes...\"). Detection then chooses only among "
    "them, so a page of handwriting is never taken for Japanese. Empty: any language, "
    "detection decides on its own.\n\n"
    "English, German and French pages are always read with all three (names with accents and "
    "umlauts) -- German pages without English, which loses their umlauts.\n\n"
    "Handwritten pages (letters, manuscripts, notes written on a form) get no searchable text: Tesseract can't read handwriting and only makes up junk words. The printed parts of such a page -- a form's heading, a page number -- stay searchable. The page images are never changed.")
LANG_MANUAL_HELP = (
    "Manual: every page is read in this one language, exactly as typed -- e.g. \"eng\", "
    "\"deu\", \"heb\" (see \"Language codes...\"). No accents from other languages are added.\n\n"
    "For a book with several languages choose Auto-detect and list them there; for languages "
    "mixed line by line, Auto-detect with \"Per word\".")


def lang_codes(text):
    """The codes in a typed list ("eng+deu", "eng deu", "eng, deu"), in order, no repeats."""
    return list(dict.fromkeys(c for c in re.split(r"[+\s,;]+", (text or "").strip()) if c))


def migrate_lang_values(values):
    """Older settings could hold several codes in the manual box ("rus+eng"): now Manual
    takes one language, so a list there becomes Auto-detect's list."""
    codes = lang_codes(values.get("ocr_lang", ""))
    if len(codes) > 1:
        if not lang_codes(values.get("lang_choices", "")):
            values["lang_choices"] = "+".join(codes)
        values["ocr_lang"] = codes[0]


def check_manual_language(auto, typed):
    """None if fine, else the message to show: Manual takes exactly one language."""
    if auto:
        return None
    codes = lang_codes(typed)
    if len(codes) == 1:
        return None
    return ("Manual takes one language (e.g. \"eng\").\n\nFor several languages choose "
            "\"Auto-detect\" and write them in \"Languages in the books\" (e.g. \"eng+deu+heb\")."
            if codes else "Type a language code for Manual (e.g. \"eng\"), or choose Auto-detect.")


_installed_langs_cache = []


def _installed_tesseract_langs():
    """The language packs Tesseract has on this PC (empty if it can't be asked)."""
    if not _installed_langs_cache:
        try:
            psp._reimport_pytesseract_if_missing()
            if psp.pytesseract is not None and psp._tesseract_working():
                _installed_langs_cache.append(set(psp.pytesseract.get_languages(config="")))
        except Exception:
            pass
    return _installed_langs_cache[0] if _installed_langs_cache else set()


def unknown_language_codes(codes):
    """Those of `codes` that are no Tesseract language: not in the "Language codes..." list,
    not one of the everyday codes the converter corrects ("ger"), not installed on this PC.
    ("eng-fra" typed for "eng+fra" cost a 406-page run, 2026-11-14.)"""
    known = {c for c, _name in OCR_LANG_CODES} | set(psp._ISO639_BIBLIOGRAPHIC_ALIASES)
    bad = [c for c in codes if c.lower() not in known and c not in known]
    if bad:
        installed = _installed_tesseract_langs()
        bad = [c for c in bad if c not in installed]
    return bad


def check_language(auto, typed, choices):
    """None if the tab's language settings can be used, else the message to show -- asked
    when a job is added, so a mistyped code never reaches the queue."""
    problem = check_manual_language(auto, typed)
    if problem:
        return problem
    bad = unknown_language_codes(lang_codes(choices) if auto else lang_codes(typed))
    if not bad:
        return None
    where = "\"Languages in the books\"" if auto else "the Manual language"
    hint = ""
    if auto and any(re.search(r"[^A-Za-z0-9_/]", c) for c in bad):
        hint = "\n\nSeveral languages are joined with + (e.g. \"eng+fra\")."
    return (f"Not a Tesseract language code in {where}: " + ", ".join(f'"{c}"' for c in bad)
            + "." + hint + "\n\nSee \"Language codes...\" for the list.")


# ==========================================================================
# Non-interactive guards
# ==========================================================================
# A couple of deep dependency-install fallbacks in process_scanned_pdf.py
# (_ask_for_djvulibre_location, reached only when DjVu input is present AND
# auto-detection failed) call the builtin input() as a last resort. There's
# no console attached to a GUI-launched process for that to read from, so
# left alone it would hang the worker thread waiting for input that can
# never arrive. Swapping in a version that raises EOFError immediately
# makes that code take the exact path it already has for "user pressed
# Enter to give up" -- verified by reading _ask_for_djvulibre_location's
# own `except EOFError: return False`, so this is the intended escape
# hatch, not a hack around it.
def _noninteractive_input(prompt=""):
    raise EOFError("GUI mode: no console for interactive input")


# ==========================================================================
# Folder-tree scanning with an explicit recursive on/off switch
# ==========================================================================
# process_scanned_pdf._scan_input_tree always walks the full tree
# (os.walk with no depth limit) -- there's no non-recursive mode in the
# CLI at all, since the interactive prompt never offered one. Reimplemented
# here rather than modified in place there, to leave the CLI's own
# behavior (and everything that depends on its exact recursive semantics)
# untouched.
def scan_input_tree(input_path, recursive=True):
    if not os.path.isdir(input_path):
        return {"image_book_dirs": [], "pdf_batch_dirs": [], "djvu_batch_dirs": [],
                "single_djvu": psp._is_djvu_file(input_path)}

    image_book_dirs, pdf_batch_dirs, djvu_batch_dirs = [], [], []

    if recursive:
        dir_iter = os.walk(input_path)
    else:
        dir_iter = [(input_path, [], None)]

    for dirpath, dirnames, _filenames in dir_iter:
        if recursive:
            # ScanTailor keeps thumbnails and speckle maps in out\cache --
            # images, but not a book.
            dirnames[:] = sorted(d for d in dirnames if d.lower() not in psp.SKIP_FOLDERS)
        images_here = psp.find_image_files(dirpath)
        pdfs_here = [f for f in os.listdir(dirpath)
                     if f.lower().endswith(".pdf") and not psp.is_output_pdf(f)]
        djvus_here = [f for f in os.listdir(dirpath) if psp._is_djvu_file(f)]
        if images_here:
            image_book_dirs.append(dirpath)
        elif pdfs_here:
            pdf_batch_dirs.append(dirpath)
        if djvus_here:
            djvu_batch_dirs.append(dirpath)

    return {"image_book_dirs": image_book_dirs, "pdf_batch_dirs": pdf_batch_dirs,
            "djvu_batch_dirs": djvu_batch_dirs, "single_djvu": False}


# ==========================================================================
# Worker: mirrors run_interactive()'s dispatch logic exactly, but driven
# by GUI-collected parameters instead of input() prompts.
# ==========================================================================
CONSOLE_ONLY_PREFIX = "\x00"
# Matches process_scanned_pdf.py's own CONSOLE_ONLY_PREFIX constant --
# duplicated as a literal rather than imported since the two files are
# meant to be usable independently (the core script has no dependency
# on the GUI at all). A line starting with this marker is live-only
# progress (per-page JBIG2 status during a single, possibly slow,
# encode) -- shown in the GUI same as any other line, but deliberately
# NOT written to the saved log file, which would otherwise pick up
# hundreds of near-identical lines for one long book.


class StreamToQueue:
    """File-like object standing in for sys.stdout for the duration of a
    job. process_pdf_document/process_image_folder/process_djvu_document
    have no log= parameter to inject -- they always log via plain print(),
    gated only by a quiet flag -- so capturing their output means
    capturing stdout itself, not passing a callback in. Buffers partial
    writes until a newline so each GUI/log-file line matches one print()
    call, the same granularity the CLI itself shows."""

    def __init__(self, emit, log_fh):
        self.emit = emit
        self.log_fh = log_fh
        self._buf = ""
        self._in_emit = False

    def write(self, s):
        self._buf += s
        while "\n" in self._buf:
            line, self._buf = self._buf.split("\n", 1)
            self._emit_line(line)

    def flush(self):
        if self._buf:
            self._emit_line(self._buf)
            self._buf = ""

    def _emit_line(self, line):
        # Guards against a pathological case, not a normal one: if
        # anything downstream of emit() ever printed (it shouldn't --
        # the real GUI's emit() only does queue.put), redirected stdout
        # would feed that print right back into this same method,
        # recursing forever. Cheap to prevent outright.
        if self._in_emit:
            return
        self._in_emit = True
        try:
            if line.startswith(CONSOLE_ONLY_PREFIX):
                self.emit("live_progress", line[len(CONSOLE_ONLY_PREFIX):])
                return
            self.emit("log", line)
            if self.log_fh:
                ts = datetime.now().strftime("%H:%M:%S")
                self.log_fh.write(f"[{ts}] {line}\n")
                self.log_fh.flush()
        finally:
            self._in_emit = False


class _ThreadRoutedStdout:
    """sys.stdout replacement that sends each thread's print() output to
    that thread's own stream. Needed once several queue submissions can
    run at the same time: contextlib.redirect_stdout swaps sys.stdout for
    the WHOLE process, so two running submissions would steal each other's
    log lines (and log files). Threads with no route registered write to
    the original stdout, as before."""

    def __init__(self, fallback):
        self._fallback = fallback
        self._routes = {}
        self._lock = threading.Lock()

    def route(self, stream):
        with self._lock:
            self._routes[threading.get_ident()] = stream

    def unroute(self):
        with self._lock:
            self._routes.pop(threading.get_ident(), None)

    def _target(self):
        return self._routes.get(threading.get_ident(), self._fallback)

    def write(self, s):
        target = self._target()
        return target.write(s) if target is not None else len(s)

    def flush(self):
        target = self._target()
        if target is not None and hasattr(target, "flush"):
            target.flush()

    def __getattr__(self, name):
        return getattr(self._target() or self._fallback, name)


def _stdout_router():
    if not isinstance(sys.stdout, _ThreadRoutedStdout):
        sys.stdout = _ThreadRoutedStdout(sys.stdout)
    return sys.stdout


MEMORY_RESERVE_FRACTION = 0.15   # keep this share of RAM free (at least MEMORY_RESERVE_MIN_GB)
MEMORY_RESERVE_MIN_GB = 4.0
# Measured 2026-10-03 on a 312-page low-resolution scan (pages enlarged 4x):
# a book's own process holds ~1.5 GB throughout, each page in flight ~1.5 GB more.
BOOK_MEMORY_GB = 3.0             # free memory a book needs to start: itself plus one page
PAGE_MEMORY_GB = 1.5             # free memory each extra page in flight needs
AUTO_DESKEW_MIN_DEG = 0.2        # AUTO in Stage 2: straighten pages tilted more than this...
AUTO_DESKEW_MAX_DEG = 23.0       # ...and less than this


def available_memory_bytes():
    """(free, total) memory for new work right now, or None if unknown.
    Free is the smaller of free RAM and Windows' remaining commit (RAM +
    page file, charged for every reservation whether used or not): the
    commit ran out first on 2026-10-03, with 12 GB of RAM still free, and
    every allocation failed."""
    try:
        if sys.platform.startswith("win"):
            import ctypes

            class MEMORYSTATUSEX(ctypes.Structure):
                _fields_ = [("dwLength", ctypes.c_ulong), ("dwMemoryLoad", ctypes.c_ulong),
                            ("ullTotalPhys", ctypes.c_ulonglong), ("ullAvailPhys", ctypes.c_ulonglong),
                            ("ullTotalPageFile", ctypes.c_ulonglong), ("ullAvailPageFile", ctypes.c_ulonglong),
                            ("ullTotalVirtual", ctypes.c_ulonglong), ("ullAvailVirtual", ctypes.c_ulonglong),
                            ("ullAvailExtendedVirtual", ctypes.c_ulonglong)]
            st = MEMORYSTATUSEX()
            st.dwLength = ctypes.sizeof(MEMORYSTATUSEX)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                return min(st.ullAvailPhys, st.ullAvailPageFile), st.ullTotalPhys
            return None
        import psutil
        vm = psutil.virtual_memory()
        return vm.available, vm.total
    except Exception:
        return None


def memory_to_spare(extra_gb=0.0):
    """Is there enough free memory to start more work -- the reserve plus
    `extra_gb` on top? (True when unknown.)"""
    mem = available_memory_bytes()
    if mem is None:
        return True
    avail, total = mem
    return avail >= max(MEMORY_RESERVE_MIN_GB * 1e9, MEMORY_RESERVE_FRACTION * total) + extra_gb * 1e9


def max_books_for_memory():
    """How many books this computer's RAM holds at once (each needs
    BOOK_MEMORY_GB), the reserve kept free; a big number when unknown."""
    mem = available_memory_bytes()
    if mem is None:
        return 1 << 16
    reserve = max(MEMORY_RESERVE_MIN_GB * 1e9, MEMORY_RESERVE_FRACTION * mem[1])
    return max(1, int((mem[1] - reserve) / (BOOK_MEMORY_GB * 1e9)))


START_WHEN_CPU_BELOW = 70.0   # %: average CPU use under which idle cores start the next book
CPU_WINDOW_S = 20             # ...measured over this long
START_SPACING_S = 30          # and at most one extra book started this often
# At most this many books at once: the oldest, plus one using the cores it
# leaves idle. Without a cap, idle spells (OCR, compression, the book-wide
# steps) kept starting books -- 8 at once on 2026-10-07, each growing past
# its 3 GB estimate as its pages piled up, until memory ran out, a worker
# died and all 6 books sharing the pool failed together.
MAX_BOOKS_AT_ONCE = 2


class SlotManager:
    """Decides on its own how many books run at once and how many pages
    each works on, so that each book is finished as soon as possible --
    books come out one after another, not all together at the end:

      * The oldest running book has first claim on every core, for its pages
        and its compression/OCR runs; the others get one page at a time.
      * A further book starts only when cores are actually idle -- average
        CPU use under START_WHEN_CPU_BELOW% for CPU_WINDOW_S seconds: the
        oldest book is in a step that runs on one core, or books that can't
        split into pages are running. Busy cores (or a busy user) start
        nothing.
      * Memory always has the last word (see try_acquire).

    Replaces a fixed "Parallel documents" number: 8 books at once on a
    16-thread laptop took 4 hours over a book that takes 14 minutes alone
    (2026-10-05). Waiting documents start strictly in queue order -- a
    ticket is (submission number, document index), and only the first
    waiting ticket in queue order (see _order) may start. Called from the
    submissions' worker threads."""

    def __init__(self, capacity=None):
        self._lock = threading.Lock()
        self.capacity = max(1, multiprocessing.cpu_count() or 1)   # pages (and books) at most
        self._busy = 0
        self._waiting = set()   # at most one ticket per submission: its next document
        self._docs = {}   # running document ticket -> can it split into parallel pages? (oldest first)
        self._front = {}  # Move to top: ticket, or (submission, None) for all of one -> rank below 0
        self._next_front = 0
        self._cpu = []    # (time, %) samples
        self._last_start = 0.0
        threading.Thread(target=self._watch_cpu, daemon=True).start()

    def set_capacity(self, n):
        pass   # automatic now; kept for callers

    def _watch_cpu(self):
        try:
            import psutil
        except ImportError:
            return
        psutil.cpu_percent(interval=None)
        while True:
            time.sleep(2)
            now = time.time()
            with self._lock:
                self._cpu.append((now, psutil.cpu_percent(interval=None)))
                self._cpu = [(t, c) for t, c in self._cpu if now - t <= CPU_WINDOW_S]

    def _cores_idle(self):
        if len(self._cpu) < CPU_WINDOW_S / 2 - 1:
            return False          # not measured long enough yet (or no psutil): don't add books
        return sum(c for _t, c in self._cpu) / len(self._cpu) < START_WHEN_CPU_BELOW

    def reserve(self, seq):
        """Keeps submission `seq`'s place in line before it has a Job (an Auto book not looked
        at yet): nothing behind it in the queue may start. Ends when it starts, or at withdraw."""
        with self._lock:
            self._waiting.add((seq, 0))

    def _order(self, ticket):
        """A document's place in the queue: order added, except that what was moved to
        the top comes first, the latest move ahead of earlier ones."""
        return (self._front.get(ticket, self._front.get((ticket[0], None), 0)), ticket)

    def move_to_front(self, tickets):
        """Move to top: these documents, in this order, go ahead of all others waiting."""
        with self._lock:
            self._next_front -= len(tickets)
            for n, ticket in enumerate(tickets):
                self._front[ticket] = self._next_front + n

    def in_queue_order(self, tickets):
        with self._lock:
            return sorted(tickets, key=self._order)

    def try_acquire(self, ticket):
        with self._lock:
            # A move to the top can change which document a submission offers next
            self._waiting = {t for t in self._waiting if t[0] != ticket[0]}
            self._waiting.add(ticket)
            if ticket != min(self._waiting, key=self._order):
                return False
            if self._busy:
                # Start another document only when a whole book's worth of
                # memory is free on top of the reserve (2026-10-03: 16 books
                # ran a 32 GB laptop out of memory), never more books than
                # the memory holds, and only onto idle cores.
                if not memory_to_spare(BOOK_MEMORY_GB) or self._busy >= max_books_for_memory():
                    return False
                if self._busy >= min(self.capacity, MAX_BOOKS_AT_ONCE) or not self._cores_idle():
                    return False
                if time.time() - self._last_start < START_SPACING_S:
                    return False
            self._waiting.discard(ticket)
            self._busy += 1
            self._last_start = time.time()
            self._cpu.clear()     # judge the next start by CPU use with this book running
            return True

    def withdraw(self, seq):
        """Submission `seq` offers no document for now."""
        with self._lock:
            self._waiting = {t for t in self._waiting if t[0] != seq}

    def release(self, n=1):
        with self._lock:
            self._busy = max(0, self._busy - n)

    def register_doc(self, ticket, splittable):
        with self._lock:
            self._docs[ticket] = bool(splittable)

    def unregister_doc(self, ticket):
        with self._lock:
            self._docs.pop(ticket, None)

    def allowance(self, ticket):
        """How many pages (and compression/OCR runs) this running document
        may have going at once right now: the oldest running book gets every
        core the others don't hold, the others one each -- so the oldest
        finishes first and fastest, and the next takes over its cores the
        moment it's done."""
        with self._lock:
            # In starting order: a book moved to the top doesn't take the cores
            # of one that was already running when it started.
            split = [t for t, can in self._docs.items() if can]
            if ticket not in split:
                return 1
            if not memory_to_spare():
                # Below the reserve: only the earliest-started book starts new
                # pages, the others hold (0) until memory frees up -- one page
                # each, as before, still kept every book growing.
                return 1 if ticket == next(iter(self._docs)) else 0
            if not memory_to_spare(BOOK_MEMORY_GB):
                return 1   # getting short: one page at a time
            if ticket != split[0]:
                return 1   # not the oldest: one page, the oldest goes first
            budget = self.capacity
            # ...and no more pages in all than this computer's memory holds:
            # RAM less the reserve and the running books' own processes, at
            # PAGE_MEMORY_GB a page. (Fixed, not from what's free right now:
            # pages take a while to fill their memory, so shares computed
            # from the free amount overshoot, then collapse.)
            mem = available_memory_bytes()
            if mem is not None:
                reserve = max(MEMORY_RESERVE_MIN_GB * 1e9, MEMORY_RESERVE_FRACTION * mem[1])
                books = len(self._docs) * (BOOK_MEMORY_GB - PAGE_MEMORY_GB) * 1e9
                budget = min(budget, int((mem[1] - reserve - books) / (PAGE_MEMORY_GB * 1e9)))
            return max(1, budget - (len(self._docs) - 1))


def remove_unfinished_output(out_path, started):
    """Removes out_path if it was written since `started` (time.time()) -- the output of a book
    that was ended mid-run, maybe mid-save. True when removed."""
    try:
        if out_path and started and os.path.isfile(out_path) and os.path.getmtime(out_path) >= started:
            os.remove(out_path)
            return True
    except OSError:
        pass
    return False


class Job:
    def __init__(self, params, emit, job_control=None, deleted_paths=None, parallel_jobs=1,
                 slots=None, seq=0, cancel_event=None):
        self.p = params
        self.emit = emit          # emit(kind, payload) -> pushed to GUI queue
        self.job_control = job_control
        # Initial slot count if no shared SlotManager is given (standalone use);
        # in the GUI, the App's shared SlotManager decides how many documents
        # run at once across every submission.
        self.parallel_jobs = max(1, int(parallel_jobs or 1))
        self.slots = slots if slots is not None else SlotManager(self.parallel_jobs)
        self.seq = seq                    # this submission's place in the queue (slot ticket order)
        self.cancel_event = cancel_event  # set when the whole submission is deleted from the queue
        # Shared (by reference, not copied) with the GUI's own App instance --
        # the GUI's "Delete Job(s)" button adds an in_path to this set directly
        # from the Tk main thread while this Job runs on its own worker
        # thread. A plain set works for this without a lock: the only two
        # operations that ever happen on it are the GUI's set.add() and this
        # class's own `in` membership test just below, in _run_inner's job
        # loop -- never a mutation concurrent with iteration OVER the set
        # itself (the loop iterates self.job_list, a separate plain list,
        # not this set), so there's no structural race to guard against.
        self.deleted_paths = deleted_paths if deleted_paths is not None else set()
        self.done_count = 0
        self.total_count = 0
        self.job_list = []
        self.log_fh = None
        self.stream = None
        self.executor = None
        self.running = {}         # out_path -> start time of each book being processed now

    def log(self, msg):
        """For the GUI wrapper's OWN messages (not the library's) --
        routed through the exact same print() -> redirected-stdout path
        as everything else, so ordering between the two never interleaves
        oddly and there's only one code path to keep correct."""
        print(msg)

    def bump(self, label):
        self.done_count += 1
        self.emit("progress", (self.done_count, self.total_count, label))

    def _stop_after_current_requested(self):
        return self.job_control is not None and self.job_control.is_stop_after_current_requested()

    def _log_stopped_after_current(self):
        remaining = self.total_count - self.done_count
        self.log(f"\n!! Stopping after the current book, as requested -- {remaining} remaining "
                  f"job(s) in this batch were left untouched (not started, so nothing to rerun for "
                  f"them). Every job finished before this point, including the one that had just "
                  f"completed, was already saved normally.")

    def _build_job_list(self, tree, input_path):
        """One flat list, in the exact order this Job will process things,
        covering every kind of input (image-folder book, batch of PDFs,
        batch of DjVu files, or a single PDF/DjVu file) -- built once,
        up front, so the GUI's queue panel can show every job before any
        of them have actually started (see the "queue_list" emit right
        after this is called), and so the processing loop itself only
        needs one dispatch site instead of three near-identical ones.
        Each entry also carries the resolved output path, used both by
        the GUI (double-click a finished row to open it) and here (passed
        straight through to whichever process_* call handles that kind)."""
        jobs = []
        if os.path.isdir(input_path):
            for d in tree["image_book_dirs"]:
                jobs.append(dict(kind="image_dir", in_path=d, out_path=psp.derive_output_path(d),
                                  label=short_name(d), display=queue_display_name(d)))
            for d in tree["pdf_batch_dirs"]:
                pdf_files = sorted(f for f in os.listdir(d)
                                    if f.lower().endswith(".pdf") and not psp.is_output_pdf(f))
                for f in pdf_files:
                    in_path = os.path.join(d, f)
                    jobs.append(dict(kind="pdf", in_path=in_path, out_path=psp.derive_output_path(in_path),
                                      label=f, display=queue_display_name(in_path, 2)))
            for d in tree["djvu_batch_dirs"]:
                djvu_files = sorted(f for f in os.listdir(d) if psp._is_djvu_file(f))
                for f in djvu_files:
                    in_path = os.path.join(d, f)
                    jobs.append(dict(kind="djvu", in_path=in_path, out_path=psp.derive_output_path(in_path),
                                      label=f, display=queue_display_name(in_path, 2)))
        elif psp._is_djvu_file(input_path):
            jobs.append(dict(kind="djvu", in_path=input_path, out_path=psp.derive_output_path(input_path),
                              label=short_name(input_path), display=queue_display_name(input_path, 2)))
        else:
            jobs.append(dict(kind="pdf", in_path=input_path, out_path=psp.derive_output_path(input_path),
                              label=short_name(input_path), display=queue_display_name(input_path, 2)))
        return jobs

    def run(self):
        p = self.p
        input_path = p["input_path"]
        log_path = None
        try:
            log_path = _make_log_path(input_path)
            self.log_fh = open(log_path, "w", encoding="utf-8")
            self.emit("logfile", log_path)
        except OSError as e:
            self.emit("log", f"(couldn't open a log file: {e} -- continuing without one)")

        # Never restored: the GUI never reads stdin, and several submissions
        # can be running at once, so a per-job save/restore would race.
        builtins.input = _noninteractive_input
        self.stream = StreamToQueue(self.emit, self.log_fh)
        router = _stdout_router()
        router.route(self.stream)
        try:
            self._run_inner()
        except psp.JobStopped:
            self.log("\n!! Stopped by user -- the file being processed when Stop was pressed "
                      "was discarded (no output written for it); any earlier files in this "
                      "batch that had already finished were already saved.")
        except SystemExit:
            self.log("\n!! Stopped: a required tool is missing and couldn't be "
                      "auto-installed. See messages above for manual install steps.")
        except Exception:
            self.log("\n!! Unexpected error:\n" + traceback.format_exc())
        finally:
            self.stream.flush()
            router.unroute()
            if self.log_fh:
                self.log_fh.close()
                # A submission deleted from the queue before it started leaves
                # nothing worth keeping -- don't leave an empty log file behind.
                if self.cancel_event is not None and self.cancel_event.is_set() and log_path:
                    try:
                        if os.path.getsize(log_path) == 0:
                            os.remove(log_path)
                    except OSError:
                        pass
            self.emit("done", None)

    def _start_book_detection(self, want_messy, want_split):
        if not (want_messy or want_split):
            return None
        detect = dict(results={}, next=[], cancel=threading.Event())
        threading.Thread(target=_detect_books, args=(self, detect, want_messy, want_split),
                         daemon=True).start()
        return detect

    def _run_inner(self):
        p = self.p
        input_path = p["input_path"]
        mode = p["mode"]

        if not os.path.exists(input_path):
            self.log(f"!! Input path does not exist: {input_path}")
            return

        if mode == "redo_ocr":
            djvu_only = False
            self.job_list = redo_ocr_job_list(input_path, p["recursive"], self.log)
        else:
            tree = scan_input_tree(input_path, recursive=p["recursive"])
            djvu_only = tree["single_djvu"] or (
                tree["djvu_batch_dirs"] and not tree["image_book_dirs"] and not tree["pdf_batch_dirs"])
            self.job_list = self._build_job_list(tree, input_path)
        if mode == "optimize":  # Auto tab: lossless optimize of a PDF as it is
            for jb in self.job_list:
                jb["kind"] = "optimize"
        self.total_count = len(self.job_list)
        if self.cancel_event is not None and self.cancel_event.is_set():
            return  # deleted from the queue before it even expanded into files
        if self.total_count == 0:
            self.log(f"No PDFs, DjVu files, or images found in {input_path}"
                      f"{' (searched recursively)' if p['recursive'] else ''}")
            return
        # Sent before anything starts processing, so the GUI's queue panel
        # can list every job (all shown as "pending") right away, rather
        # than only learning about job N once job N-1 has already finished.
        self.emit("queue_list", list(self.job_list))

        self.log(f"=== Scanned document -> PDF processor (GUI, core version {psp.SCRIPT_VERSION}) ===")
        self.log(f"Input: {input_path}")
        self.log(f"Mode: {mode}    Recursive: {p['recursive']}    Jobs found: {self.total_count}")
        if p.get("page_range") is not None:
            r = p["page_range"]
            self.log(f"Page/image range: {r.start + 1}-{r.stop} (applied independently to each "
                      f"PDF/DjVu/image-folder found)\n")
        else:
            self.log("")

        self.log("Checking dependencies...")
        if not psp.check_python_deps_availability(self.log):
            self.log("!! Cannot start: one or more required Python packages are missing (see "
                      "above). Go to the Prerequisites tab and click Install (or \"Install All "
                      "Missing\"), then try again -- no restart needed once that finishes.")
            return
        try:
            jbig2_encoder_path = None
            if mode != "redo_ocr":   # the OCR tab never touches the page images
                psp.require_jbig2dec()
                jbig2_encoder_path = psp.require_jbig2_encoder()
                self.log(f"(Using JBIG2 encoder: {jbig2_encoder_path})")
            if djvu_only:
                psp.require_djvulibre()
            if not psp.check_tesseract_availability(self.log):
                psp.install_tesseract(self.log)
        except SystemExit:
            raise

        target_x_height = p["target_x_height"]
        despeckle_max_px = p["despeckle_max_px"]
        near_text_max_px = p.get("near_text_max_px", 10.0)
        mono_force_flatten = p.get("mono_force_flatten", "flatten")
        photo_format = p.get("photo_format")
        encoder_param = p.get("encoder_param")
        do_downscale = p.get("do_downscale", False)
        dpi_threshold = p.get("dpi_threshold")
        downscale_mode = p.get("downscale_mode", "dpi")
        downscale_percent = p.get("downscale_percent")
        messy = p.get("messy", False)
        ocr_mode = p.get("ocr_mode", "keep")
        ocr_lang = p.get("ocr_lang", "eng")
        # "Detect language": how, on the pipelines (the OCR tab's own takes lang_scope itself)
        book_lang = (ocr_lang if ocr_lang != "auto" else
                     psp.auto_lang_spec(p.get("lang_scope"), p.get("lang_choices", "")))
        keep_covers = p["keep_covers"]
        do_deskew = p["do_deskew"]
        deskew_lo = p["deskew_lo"]
        deskew_hi = p["deskew_hi"]
        page_range = p.get("page_range")

        # ocr_lang goes in common_kwargs (same keyword name/meaning on all
        # three process_* functions) -- ocr_mode does NOT, since process_
        # pdf_document takes it as a required POSITIONAL (same slot the
        # old keep_ocr occupied, passed explicitly at its own call site
        # below) while process_image_folder/process_djvu_document take it
        # as an ordinary keyword; folding it into common_kwargs too would
        # collide with that positional at the PDF call site ("got multiple
        # values for argument"). ocr_mode="keep" is a logged no-op for
        # image/DjVu input (neither carries its own OCR text the way a
        # PDF can), so passing it through explicitly at their own call
        # sites below is simpler than special-casing djvu_only the way
        # keep_ocr used to.
        # picture by picture, in a book whose pictures are not all levelled (read in apply_photo_adjustments)
        os.environ[psp.GREY_PICTURES_ENV] = p.get("grey_pictures", "auto")
        if p.get("levels_grey_pictures") and not p.get("auto_levels"):
            os.environ[psp.GREY_LEVELS_ENV] = "1"
        else:
            os.environ.pop(psp.GREY_LEVELS_ENV, None)
        common_kwargs = dict(keep_covers=keep_covers, quiet=False, despeckle_max_px=despeckle_max_px,
                              batch_size=p.get("jbig2_batch_size", psp.JBIG2_BATCH_SIZE),
                              convert_grayscale=p.get("convert_grayscale", False),
                              auto_levels=p.get("auto_levels", False), near_text_max_px=near_text_max_px,
                              black_cap=p.get("auto_levels_black_cap", 70.0),
                              white_cap=p.get("auto_levels_white_cap", 185.0),
                              gamma=p.get("auto_levels_curve", 1.0),
                              limit_curve=p.get("auto_levels_limit_curve", True),
                              detect_content_area_enabled=p.get("detect_content_area", False),
                              downscale_mode=downscale_mode, downscale_percent=downscale_percent,
                              ocr_lang=book_lang, jbig2_threshold=p.get("jbig2_threshold"),
                              mono_dirt=p.get("mono_dirt"),
                              remove_pencil=p.get("remove_pencil", False),   # "Page dirt" (None: the default); "Remove pencil marks" (optional)
                              crop_as_ticked=p.get("crop_as_ticked", False),
                              picture_pages=p.get("picture_pages", "edge"))
        # page_size_mode/extra_padding_px are supported by all three
        # process_* functions now (process_djvu_document included -- see
        # its own changelog entry), but stay a separate dict rather than
        # folding into common_kwargs since process_pdf_document takes
        # ocr_mode positionally (see the comment above common_kwargs) and
        # this keeps that same "assembled once, spread at each call site"
        # pattern rather than mattering here either way.
        page_size_kwargs = dict(
            page_size_mode=p.get("page_size_mode", "uniform"),
            extra_padding_px=_margin_value(p.get("extra_padding_px", 0)),
            blank_pages=blank_pages_code(p.get("blank_pages", "pagination")))
        hybrid_use_top_layer = p.get("hybrid_use_top_layer", False)
        hybrid_layer_mode = p.get("hybrid_layer_mode", "layer")
        content_area_crop = p.get("content_area_crop", False)
        split_spreads = p.get("split_spreads", False)
        page_plan_kwargs = dict(auto_rotate=p.get("auto_rotate", False),
                                drop_duplicates=p.get("drop_duplicates", False))
        keep_scratch_folders = p.get("keep_scratch_folders", False)
        dpi_mode = p.get("dpi_mode", "metadata_first")
        assumed_page_size = p.get("assumed_page_size", "B5")

        is_batch = os.path.isdir(input_path)

        # "Detect per book" on the Mono/Hybrid tabs (user, 2026-10-25): clean or
        # messy scan and open-face or not, found for each book the way the Auto
        # tab finds them -- by a helper thread staying one book ahead of the
        # queue; a book waits for its result before it starts.
        detect = self._start_book_detection(messy == "auto", split_spreads == "auto")

        # One kwargs dict per book "kind", built once (identical for every
        # book of that kind in this submission) -- mirrors exactly what the
        # old single-process loop passed to each of the three process_*
        # functions, just captured instead of called immediately, since
        # run_queued_book (in the core module) is the one thing actually
        # calling them now, inside a worker process. Kept as three separate
        # dicts rather than one merged/generic one because the three
        # functions' own signatures genuinely differ (messy vs
        # mono_force_flatten vs neither, ocr_mode positional vs keyword,
        # keep_scratch_folders present or not) -- see run_queued_book's own
        # docstring for why guessing a one-size-fits-all dict here would be
        # the wrong move.
        kind_kwargs = {
            "image_dir": dict(
                mode=mode, target_x_height=target_x_height, do_deskew=do_deskew, deskew_lo=deskew_lo,
                deskew_hi=deskew_hi, photo_format=photo_format, encoder_param=encoder_param,
                do_downscale=do_downscale, dpi_threshold=dpi_threshold,
                jbig2_encoder_path=jbig2_encoder_path, messy=messy, page_range=page_range,
                content_area_crop=content_area_crop, keep_scratch_folders=keep_scratch_folders,
                dpi_mode=dpi_mode, assumed_page_size=assumed_page_size, ocr_mode=ocr_mode,
                split_spreads=split_spreads, **page_plan_kwargs, **page_size_kwargs, **common_kwargs),
            "pdf": dict(
                mode=mode, target_x_height=target_x_height, ocr_mode=ocr_mode, do_deskew=do_deskew,
                deskew_lo=deskew_lo, deskew_hi=deskew_hi, photo_format=photo_format,
                encoder_param=encoder_param, do_downscale=do_downscale, dpi_threshold=dpi_threshold,
                jbig2_encoder_path=jbig2_encoder_path, messy=messy,
                mono_force_flatten=mono_force_flatten, page_range=page_range,
                hybrid_use_top_layer=hybrid_use_top_layer, hybrid_layer_mode=hybrid_layer_mode,
                content_area_crop=content_area_crop,
                keep_scratch_folders=keep_scratch_folders, split_spreads=split_spreads,
                **page_plan_kwargs, **page_size_kwargs, **common_kwargs),
            "djvu": dict(
                mode=mode, target_x_height=target_x_height, do_deskew=do_deskew, deskew_lo=deskew_lo,
                deskew_hi=deskew_hi, photo_format=photo_format, encoder_param=encoder_param,
                do_downscale=do_downscale, dpi_threshold=dpi_threshold,
                jbig2_encoder_path=jbig2_encoder_path, mono_force_flatten=mono_force_flatten,
                ocr_mode=ocr_mode, page_range=page_range, content_area_crop=content_area_crop,
                **page_size_kwargs, **common_kwargs),
            "optimize": dict(quiet=False),
            # OCR tab: Tesseract pages side by side, the cores shared among the parallel books
            "redo_ocr": dict(ocr_lang=ocr_lang, lang_scope=p.get("lang_scope", "book"),
                             lang_choices=p.get("lang_choices", ""),
                             redo=p.get("redo", "always"),
                             workers=max(1, min(8, (os.cpu_count() or 4) // max(1, self.slots.capacity)))),
        }

        # Every drained log line gets its book's own label prefixed only
        # once more than one book can genuinely be in flight together --
        # at the default self.parallel_jobs == 1, log output (and the saved
        # log file) is byte-for-byte identical to the old strictly-
        # sequential behavior, deliberately.
        prefix_labels = self.slots.capacity > 1
        log_mp_queue = multiprocessing.Queue()

        label_paths = {jb["label"]: jb["in_path"] for jb in self.job_list}
        trackers = {}

        def drain_log_queue():
            while True:
                try:
                    label, line = log_mp_queue.get_nowait()
                except queue.Empty:
                    return
                path = label_paths.get(label)
                if path is not None:
                    tracker = trackers.setdefault(path, DocProgress())
                    if tracker.feed(line):
                        self.emit("doc_progress", (path, tracker.frac))
                if not prefix_labels:
                    self.log(line)
                elif line.startswith(CONSOLE_ONLY_PREFIX):
                    # Live-progress line: the marker has to stay first, or the
                    # line lands in the log as clutter instead of updating in place.
                    self.log(f"{CONSOLE_ONLY_PREFIX}[{label}] {line[len(CONSOLE_ONLY_PREFIX):]}")
                else:
                    self.log(f"[{label}] {line}")

        stop_immediate = False
        stopped_after_current = False
        n_deleted = 0       # documents removed from the queue (Delete Job(s)) before they started
        # Documents start only when the shared SlotManager grants a slot, so
        # the pool itself may hold as many workers as the machine has cores
        # (they're only spawned when actually used) -- the slot count, not
        # the pool size, is what limits how many run at once across every
        # submission, and it can change while a submission is running.
        # One entry per running image-folder book: how many of its pages may
        # run at once, refreshed from the SlotManager on every loop tick
        # (read live by the book's own page loop -- see
        # psp.run_queued_book / _run_image_pages_parallel).
        page_allowances = multiprocessing.Array("i", 64, lock=False)
        free_allowance_slots = list(range(64))
        with ProcessPoolExecutor(max_workers=max(1, multiprocessing.cpu_count()),
                                  initializer=psp.init_queue_worker,
                                  initargs=(self.job_control, log_mp_queue, page_allowances)) as executor:
            self.executor = executor   # App._queue_worker_pids reads its processes (Pause)
            futures = {}
            not_started = list(range(len(self.job_list)))
            submissions_done = False

            def submit_more():
                nonlocal submissions_done, stopped_after_current, stop_immediate, n_deleted
                while not submissions_done:
                    # Asked afresh each time: Move to top can change the order at any moment
                    docs = self.slots.in_queue_order([(self.seq, i) for i in not_started])
                    if not docs or (self.cancel_event is not None and self.cancel_event.is_set()):
                        self.slots.withdraw(self.seq)
                        submissions_done = True
                        return
                    doc = docs[0]
                    idx = doc[1]
                    jb = self.job_list[idx]
                    if jb["in_path"] in self.deleted_paths:
                        self.slots.withdraw(self.seq)
                        self.emit("queue_status", (idx, "deleted"))
                        not_started.remove(idx)
                        # Counted, but not shown as progress: the line under the log read
                        # "1/1: <deleted job>" while another book was still running
                        self.done_count += 1
                        n_deleted += 1
                        continue
                    if self._stop_after_current_requested():
                        self.slots.withdraw(self.seq)
                        self._log_stopped_after_current()
                        submissions_done = True
                        stopped_after_current = True
                        return
                    if self.job_control is not None and self.job_control.is_stopped():
                        self.slots.withdraw(self.seq)
                        submissions_done = True
                        stop_immediate = True
                        return
                    if self.job_control is not None and self.job_control.is_paused():
                        self.slots.withdraw(self.seq)  # don't hold the line while paused
                        return
                    found = None
                    if detect is not None:
                        detect["next"] = [i for _seq, i in docs[:2]]
                        found = detect["results"].get(idx)
                        if found is None:
                            self.slots.withdraw(self.seq)
                            return  # still being checked
                    if not self.slots.try_acquire(doc):
                        return  # no free slot yet (or an earlier-queued document is next)
                    not_started.remove(idx)
                    book_kwargs = kind_kwargs[jb["kind"]]
                    book_split = split_spreads
                    if found is not None:
                        book_kwargs = dict(book_kwargs)
                        if "messy" in book_kwargs and found["messy"] is not None:
                            book_kwargs["messy"] = found["messy"]
                        if "split_spreads" in book_kwargs and found["split"] is not None:
                            book_kwargs["split_spreads"] = book_split = found["split"]
                    # Pages of one book can run on several slots: image folders, and
                    # PDFs of open-face scans (those are processed as image folders).
                    splittable = ((jb["kind"] == "image_dir"
                                   or (jb["kind"] == "pdf" and (book_split or any(page_plan_kwargs.values()))))
                                  and bool(free_allowance_slots))
                    self.slots.register_doc(doc, splittable)
                    slot_i = None
                    if splittable:
                        slot_i = free_allowance_slots.pop()
                        page_allowances[slot_i] = self.slots.allowance(doc)
                    self.emit("queue_status", (idx, "active"))
                    self.log(f"\n=== {jb['in_path']} ===")
                    if found is not None:
                        self.log("Detected for this book: " + "; ".join(found["notes"]))
                    fut = executor.submit(
                        psp.run_queued_book, jb["kind"], jb["in_path"], jb["out_path"], jb["label"],
                        book_kwargs, slot_i)
                    futures[fut] = (idx, jb, doc, slot_i)
                    self.running[jb["out_path"]] = time.time()

            try:
                submit_more()
                while futures or (not submissions_done and not stop_immediate):
                    if futures:
                        done, _pending = futures_wait(list(futures.keys()), timeout=0.2,
                                                        return_when=FIRST_COMPLETED)
                    else:
                        done = ()
                        time.sleep(0.2)
                    drain_log_queue()
                    for fut in done:
                        idx, jb, doc, slot_i = futures.pop(fut)
                        t0 = self.running.pop(jb["out_path"], 0)
                        self.slots.unregister_doc(doc)
                        if slot_i is not None:
                            free_allowance_slots.append(slot_i)
                        self.slots.release()
                        try:
                            status, detail = fut.result()
                        except Exception as e:
                            status, detail = "failed", str(e)
                        if status == "failed" and self.job_control is not None and self.job_control.is_stopped():
                            status = "stopped"   # its helpers were ended by Stop immediately
                        if status == "done":
                            self.emit("queue_status", (idx, "done"))
                        elif status == "stopped":
                            self.emit("queue_status", (idx, "stopped"))
                            stop_immediate = True
                            # Stop immediately ends the book's process wherever it is, maybe
                            # while saving: an output written during this run is incomplete
                            if remove_unfinished_output(jb["out_path"], t0):
                                self.log(f"   (removed the unfinished output {os.path.basename(jb['out_path'])})")
                        else:
                            self.log(f"!! Failed on {jb['in_path']}: {detail}")
                            self.emit("queue_status", (idx, "failed"))
                        self.bump(jb["label"])
                    drain_log_queue()
                    for proc in list(getattr(executor, "_processes", {}).values()):
                        if proc.pid:
                            end_with_app(proc.pid)
                    if not stop_immediate:
                        submit_more()
                    for _i, _jb, doc, slot_i in futures.values():
                        if slot_i is not None:
                            page_allowances[slot_i] = self.slots.allowance(doc)
                drain_log_queue()
            finally:
                if detect is not None:
                    detect["cancel"].set()
                self.slots.withdraw(self.seq)
                if futures:  # only on an unexpected error: give back whatever slots were held
                    for _i, _jb, doc, _slot in futures.values():
                        self.slots.unregister_doc(doc)
                    self.slots.release(len(futures))

        if stop_immediate:
            # Re-raised (a fresh instance -- the real one happened inside a
            # worker process and was translated to ("stopped", None) rather
            # than crossing the process boundary as a live exception) so it
            # propagates out of _run_inner and up to run()'s own handler,
            # exactly as the old single-process code's own `raise` did.
            raise psp.JobStopped()
        if stopped_after_current:
            return

        if self.job_list and n_deleted == len(self.job_list):
            # Nothing ran: "=== All jobs finished ===" here read as the whole queue
            # having ended while another book was still running (user, 2026-11-14)
            self.log(f"\n-- {input_path}: removed from the queue before it started -- nothing was "
                     f"processed. Other jobs in the queue are not affected. --")
            return
        # Names this submission only. "All jobs finished" is the queue's to say, once
        # nothing is running or waiting (App._idle_if_finished) -- user, 2026-11-14.
        self.log(f"\n=== Finished: {input_path}"
                 + (f" ({n_deleted} removed from the queue, not processed)" if n_deleted else "") + " ===")


def _detect_books(job, detect, want_messy, want_split):
    """The helper thread behind "Detect per book": fills detect["results"][i] for the
    books in detect["next"] -- the next to start and the one after it, in queue order
    (a book moved to the top is checked next, not after all those before it)."""
    import book_classifier as BC
    cancel = detect["cancel"]
    while True:
        if job.job_control is not None and job.job_control.is_stopped():
            cancel.set()
        if cancel.is_set():
            return
        i = next((n for n in detect["next"] if n not in detect["results"]), None)
        if i is None:
            time.sleep(0.5)
            continue
        jb = job.job_list[i]
        found = dict(messy=True if want_messy else None, split=False if want_split else None, notes=[])
        if jb["kind"] not in ("pdf", "image_dir"):
            found["notes"].append("can't look inside a DjVu file -> " +
                                  ("messy scan, " if want_messy else "") + "not split")
        else:
            try:
                messy, open_face, notes = BC.detect_for_run(
                    jb["in_path"], want_messy, want_split, cancel_event=cancel, on_worker=end_with_app)
                found["notes"] = notes
                if want_messy:
                    found["messy"] = messy
                if want_split:
                    found["split"] = open_face
            except BC.Cancelled:
                return
            except Exception as e:     # never stop the run over it: the safer choices
                found["notes"].append(f"couldn't check ({type(e).__name__}: {e}) -> " +
                                      ("messy scan, " if want_messy else "") + "not split")
        detect["results"][i] = found


def _make_log_path(input_path):
    base_dir = input_path if os.path.isdir(input_path) else (os.path.dirname(input_path) or ".")
    ts = datetime.now().strftime("%Y%m%d_%H%M%S")
    out_dir = base_dir if psp.folder_is_writable(base_dir) else os.getcwd()
    # Several submissions can start in the same second (the Auto tab queues
    # one per book): number the name instead of overwriting another's log.
    path = os.path.join(out_dir, f"process_log_{ts}.txt")
    n = 1
    while True:
        try:
            with open(path, "x", encoding="utf-8"):
                pass
            return path
        except FileExistsError:
            n += 1
            path = os.path.join(out_dir, f"process_log_{ts}_{n}.txt")


# ==========================================================================
# GUI
# ==========================================================================
FIELD_PAD = dict(padx=6, pady=4)


class Tooltip:
    """A small popup that appears near the mouse after a brief hover over
    `widget`, showing `text`, then disappears on mouse-leave or click --
    the usual "hovering box" behavior of the little (?) icons in most
    Windows/Mac apps (there's no single universal name for them; "tooltip"
    is the closest thing to a standard term, and what's used throughout
    this file). Plain tkinter/ttk has no built-in widget for this, so it's
    built here from a borderless Toplevel positioned under the trigger
    widget. The short delay (rather than showing instantly) avoids a
    popup flashing open on every incidental mouse pass across the window;
    wraplength keeps a long explanation readable as a paragraph instead of
    one very wide unreadable line."""

    def __init__(self, widget, text, delay_ms=400, wraplength=460, click_shows=False):
        self.widget = widget
        self.text = text
        self.delay_ms = delay_ms
        self.wraplength = wraplength
        self._after_id = None
        self._tip = None
        widget.bind("<Enter>", self._schedule, add="+")
        widget.bind("<Leave>", self._hide, add="+")
        # (?) help icons: a click opens the help at once (or closes it when open)
        # -- many people click rather than hover (user, 2026-10-14); on other
        # widgets a click still just hides the tooltip
        widget.bind("<ButtonPress>", self._toggle if click_shows else self._hide, add="+")

    def _toggle(self, _event=None):
        self._cancel_pending()
        if self._tip is not None:
            self._hide()
        else:
            self._show()

    def _schedule(self, _event=None):
        self._cancel_pending()
        self._after_id = self.widget.after(self.delay_ms, self._show)

    def _cancel_pending(self):
        if self._after_id is not None:
            try:
                self.widget.after_cancel(self._after_id)
            except Exception:
                pass
            self._after_id = None

    def _show(self):
        if self._tip is not None or not self.widget.winfo_exists():
            return
        x = self.widget.winfo_rootx()
        y = self.widget.winfo_rooty() + self.widget.winfo_height() + 4
        tw = tk.Toplevel(self.widget)
        self._tip = tw
        tw.wm_overrideredirect(True)  # no title bar/border -- a plain hovering box
        # Also give the bare Toplevel itself the label's own background,
        # as cheap insurance against a Toplevel's own default (black)
        # background showing at its edges for the one frame before the
        # label inside it has been sized -- belt-and-braces alongside the
        # update()/lift() call below, which is what actually forces that
        # sizing to happen before anything is shown.
        tw.configure(background="#ffffcc")
        try:
            tw.wm_attributes("-topmost", True)
        except Exception:
            pass
        tw.wm_geometry(f"+{x}+{y}")
        # Plain tk.Label, not ttk.Label -- verified directly by comparing
        # the two side by side: a ttk.Label given explicit background/
        # foreground colors here rendered as an empty, invisible popup (ttk
        # widgets take their look from the active theme's style rather than
        # reliably honoring per-widget color options passed at construction
        # time), where tk.Label -- no theme layer to go through -- shows
        # exactly the colors given.
        # tk.Label has no theme layer to fight with.
        tk.Label(tw, text=self.text, justify="left", wraplength=self.wraplength,
                 background="#ffffcc", foreground="#1a1a1a", relief="solid",
                 borderwidth=1, padx=6, pady=4).pack()
        # Force a full geometry settle + paint right away, rather than
        # leaving it to whenever the event loop next gets around to it.
        # Verified directly this matters: a Label using wraplength (every
        # real tooltip here is multi-line) needs a SECOND geometry pass to
        # settle on its final wrapped height -- Tk first sizes it as if
        # unwrapped, then rewraps -- so skipping this update() left the
        # popup showing only a thin sliver at the first, pre-wrap height
        # instead of the full wrapped text.
        tw.update()
        tw.lift()

    def _hide(self, _event=None):
        self._cancel_pending()
        if self._tip is not None:
            try:
                self._tip.destroy()
            except Exception:
                pass
            self._tip = None


def ask_three_way(parent, title, message, choices):
    """Modal dialog offering more than the two options plain tkinter's own
    messagebox.askyesno/askyesnocancel support -- needed for Stop, which
    has to distinguish "stop after the current book" from "stop right
    now" rather than collapsing them into a single yes/no. `choices` is a
    list of (return_value, button_text, is_default) tuples; returns
    whichever return_value's button was clicked, or None if the dialog
    was closed without choosing one (the window's [x], or Escape) -- same
    "None means cancelled" convention messagebox itself uses, so callers
    can treat this like any other confirmation dialog. Built as a plain
    modal Toplevel (grab_set + wait_window), the standard tkinter pattern
    for "block the caller until the user answers," rather than reusing
    Tooltip's borderless popup, which is deliberately non-modal and has no
    buttons at all."""
    win = tk.Toplevel(parent)
    win.title(title)
    win.transient(parent)
    win.resizable(False, False)
    result = {"value": None}

    body = ttk.Frame(win, padding=16)
    body.pack(fill="both", expand=True)
    ttk.Label(body, text=message, justify="left", wraplength=420).pack(anchor="w")

    btn_row = ttk.Frame(body)
    btn_row.pack(fill="x", pady=(16, 0))

    def choose(value):
        result["value"] = value
        win.destroy()

    default_btn = None
    for value, text, is_default in choices:
        b = ttk.Button(btn_row, text=text, command=lambda v=value: choose(v))
        b.pack(side="left", padx=(0, 8))
        if is_default:
            default_btn = b
    win.protocol("WM_DELETE_WINDOW", lambda: choose(None))
    win.bind("<Escape>", lambda _e: choose(None))

    # Center over the parent window rather than wherever the WM defaults
    # to (often the screen's top-left corner) -- matches where every
    # other dialog in this app (messagebox's own) already appears.
    win.update_idletasks()
    px, py = parent.winfo_rootx(), parent.winfo_rooty()
    pw, ph = parent.winfo_width(), parent.winfo_height()
    ww, wh = win.winfo_width(), win.winfo_height()
    win.geometry(f"+{px + max(0, (pw - ww) // 2)}+{py + max(0, (ph - wh) // 3)}")

    win.grab_set()
    if default_btn is not None:
        default_btn.focus_set()
    parent.wait_window(win)
    return result["value"]


def help_icon(parent, text, **pack_opts):
    """A small '(?)' label that shows `text` in a Tooltip on hover --
    the standard place to put an explanation that would otherwise be a
    permanent paragraph of small print next to every option. Returns the
    label in case the caller wants to pack it somewhere specific;
    otherwise packs it to the left with a little breathing room, which is
    the common case here."""
    opts = dict(side="left", padx=(4, 0))
    opts.update(pack_opts)
    lbl = ttk.Label(parent, text="(?)", foreground="#3a6ea5", cursor="question_arrow")
    lbl.pack(**opts)
    Tooltip(lbl, text, click_shows=True)
    return lbl


# Common Tesseract language codes -- not the tool's own tooltip (this list
# is too long to be readable as a hover popup, per direct request: "add a
# help button that gives a list (if that's not too long)"), so it gets its
# own small scrollable reference window instead (show_ocr_lang_help,
# below). Tesseract's OWN codes, exactly as passed to its "-l" option (and
# to this GUI's language field) -- not ISO 639 codes in general, though
# most single-language ones match ISO 639-2/B. Auto-detect's list joins several
# with "+", e.g. "eng+deu+heb"; Manual takes one.
OCR_LANG_CODES = [
    ("afr", "Afrikaans"), ("amh", "Amharic"), ("ara", "Arabic"), ("asm", "Assamese"),
    ("aze", "Azerbaijani"), ("aze_cyrl", "Azerbaijani (Cyrillic)"), ("bel", "Belarusian"),
    ("ben", "Bengali"), ("bod", "Tibetan"), ("bos", "Bosnian"), ("bul", "Bulgarian"),
    ("cat", "Catalan"), ("ceb", "Cebuano"), ("ces", "Czech"), ("chi_sim", "Chinese (Simplified)"),
    ("chi_tra", "Chinese (Traditional)"), ("chr", "Cherokee"), ("cym", "Welsh"),
    ("dan", "Danish"), ("deu", "German"), ("dzo", "Dzongkha"), ("ell", "Greek"),
    ("eng", "English"), ("enm", "English, Middle (1100-1500)"), ("epo", "Esperanto"),
    ("est", "Estonian"), ("eus", "Basque"), ("fas", "Persian"), ("fin", "Finnish"),
    ("fra", "French"), ("frk", "German (Fraktur)"), ("frm", "French, Middle (ca. 1400-1600)"),
    ("gle", "Irish"), ("glg", "Galician"), ("grc", "Greek, Ancient"), ("guj", "Gujarati"),
    ("hat", "Haitian Creole"), ("heb", "Hebrew"), ("hin", "Hindi"), ("hrv", "Croatian"),
    ("hun", "Hungarian"), ("hye", "Armenian"), ("iku", "Inuktitut"), ("ind", "Indonesian"),
    ("isl", "Icelandic"), ("ita", "Italian"), ("ita_old", "Italian (Old)"), ("jav", "Javanese"),
    ("jpn", "Japanese"), ("kan", "Kannada"), ("kat", "Georgian"), ("kat_old", "Georgian (Old)"),
    ("kaz", "Kazakh"), ("khm", "Khmer"), ("kir", "Kyrgyz"), ("kor", "Korean"),
    ("kur", "Kurdish"), ("lao", "Lao"), ("lat", "Latin"), ("lav", "Latvian"),
    ("lit", "Lithuanian"), ("ltz", "Luxembourgish"), ("mal", "Malayalam"), ("mar", "Marathi"),
    ("mkd", "Macedonian"), ("mlt", "Maltese"), ("mon", "Mongolian"), ("mri", "Maori"),
    ("msa", "Malay"), ("mya", "Burmese"), ("nep", "Nepali"), ("nld", "Dutch"),
    ("nor", "Norwegian"), ("oci", "Occitan"), ("ori", "Oriya"), ("pan", "Punjabi"),
    ("pol", "Polish"), ("por", "Portuguese"), ("pus", "Pashto"), ("que", "Quechua"),
    ("ron", "Romanian"), ("rus", "Russian"), ("san", "Sanskrit"), ("sin", "Sinhala"),
    ("slk", "Slovak"), ("slv", "Slovenian"), ("snd", "Sindhi"), ("spa", "Spanish"),
    ("spa_old", "Spanish (Old)"), ("sqi", "Albanian"), ("srp", "Serbian"),
    ("srp_latn", "Serbian (Latin)"), ("swa", "Swahili"), ("swe", "Swedish"), ("syr", "Syriac"),
    ("tam", "Tamil"), ("tel", "Telugu"), ("tgk", "Tajik"), ("tgl", "Tagalog"), ("tha", "Thai"),
    ("tir", "Tigrinya"), ("ton", "Tonga"), ("tur", "Turkish"), ("uig", "Uyghur"),
    ("ukr", "Ukrainian"), ("urd", "Urdu"), ("uzb", "Uzbek"), ("uzb_cyrl", "Uzbek (Cyrillic)"),
    ("vie", "Vietnamese"), ("yid", "Yiddish"), ("yor", "Yoruba"),
]


def show_ocr_lang_help(parent):
    """Non-modal reference window listing common Tesseract language codes
    (OCR_LANG_CODES above) -- opened by the "Language codes..." button
    next to the OCR language field. Not modal (no grab_set/wait_window,
    unlike ask_three_way above) since there's nothing to answer here --
    the person should be free to leave it open, read off a code, and type
    it into the language field without the window blocking that."""
    win = tk.Toplevel(parent)
    win.title("Tesseract language codes")
    win.geometry("460x520")

    body = ttk.Frame(win, padding=10)
    body.pack(fill="both", expand=True)
    ttk.Label(body, text='Manual takes one code, e.g. "heb". Auto-detect\'s "Languages in the books" '
                          'takes several joined with "+", e.g. "eng+deu+heb".',
              justify="left", wraplength=430).pack(anchor="w", pady=(0, 8))

    list_frame = ttk.Frame(body)
    list_frame.pack(fill="both", expand=True)
    scrollbar = ttk.Scrollbar(list_frame, orient="vertical")
    text = tk.Text(list_frame, wrap="none", yscrollcommand=scrollbar.set, font=("Courier", 10),
                    borderwidth=0, highlightthickness=0)
    scrollbar.configure(command=text.yview)
    scrollbar.pack(side="right", fill="y")
    text.pack(side="left", fill="both", expand=True)
    width = max(len(code) for code, _ in OCR_LANG_CODES)
    for code, name in OCR_LANG_CODES:
        text.insert("end", f"{code.ljust(width)}   {name}\n")
    text.configure(state="disabled")

    ttk.Button(body, text="Close", command=win.destroy).pack(pady=(8, 0))

    win.update_idletasks()
    px, py = parent.winfo_rootx(), parent.winfo_rooty()
    win.geometry(f"+{px + 40}+{py + 40}")


def run_analysis_with_progress(tab, button, work, cancelled_exc, on_done, title="Analyzing..."):
    """Runs work(progress, cancel_event) on a background thread with a small
    progress window (Cancel stops it), then calls on_done(result) on the Tk
    thread. `button` is disabled meanwhile."""
    prog = tk.Toplevel(tab)
    prog.title(title)
    prog.transient(tab.winfo_toplevel())
    prog.resizable(False, False)
    body = ttk.Frame(prog, padding=14)
    body.pack(fill="both", expand=True)
    status = ttk.Label(body, text="Starting...", width=64, wraplength=460, justify="left")
    status.pack(anchor="w")
    # Moves on its own until the first real progress arrives, so the window
    # never looks frozen while the first sample pages are still being worked on.
    bar = ttk.Progressbar(body, mode="indeterminate", length=460)
    bar.pack(fill="x", pady=(8, 8))
    bar.start(15)
    cancel_event = threading.Event()
    events = queue.Queue()
    started = time.time()
    bottom = ttk.Frame(body)
    bottom.pack(fill="x")
    elapsed = ttk.Label(bottom, text="Elapsed 0:00", foreground="#555555")
    elapsed.pack(side="left")

    def tick():
        if prog.winfo_exists():
            secs = int(time.time() - started)
            elapsed.configure(text=f"Elapsed {secs // 60}:{secs % 60:02d}")
            prog.after(1000, tick)

    prog.after(1000, tick)

    def on_cancel():
        cancel_event.set()
        status.configure(text="Cancelling...")
        cancel_btn.configure(state="disabled")

    cancel_btn = ttk.Button(bottom, text="Cancel", command=on_cancel)
    cancel_btn.pack(side="right")
    prog.protocol("WM_DELETE_WINDOW", on_cancel)
    button.configure(state="disabled")

    def worker():
        try:
            events.put(("done", work(lambda d, n, m: events.put(("progress", d, n, m)), cancel_event)))
        except cancelled_exc:
            events.put(("cancelled",))
        except Exception as e:
            events.put(("error", f"{type(e).__name__}: {e}"))

    threading.Thread(target=worker, daemon=True).start()

    def poll():
        try:
            while True:
                ev = events.get_nowait()
                if ev[0] == "progress":
                    _, d, n, m = ev
                    if d > 0 and str(bar.cget("mode")) == "indeterminate":
                        bar.stop()
                        bar.configure(mode="determinate")
                    if str(bar.cget("mode")) == "determinate":
                        bar.configure(maximum=max(1, n), value=d)
                    if not cancel_event.is_set():
                        status.configure(text=m)
                    continue
                prog.destroy()
                button.configure(state="normal")
                if ev[0] == "done":
                    on_done(ev[1])
                elif ev[0] == "error":
                    messagebox.showerror("Analysis failed", ev[1])
                return
        except queue.Empty:
            pass
        tab.after(150, poll)

    tab.after(150, poll)


def show_text_recommendation(tab, result, advisor):
    """Results of text_advisor.analyze: projected text size and encoding time
    for each setting, the recommended one marked; "Use this setting" fills in
    the tab's Text compression option."""
    win = tk.Toplevel(tab)
    win.title(f"Text compression -- {result['book_label']}")
    win.transient(tab.winfo_toplevel())
    body = ttk.Frame(win, padding=14)
    body.pack(fill="both", expand=True)
    intro = (f"Tested {result['sample_pages']} pages of this {result['n_pages']}-page book with the settings on "
             f"this tab.\n\n{result['why']}\n\nProjections for the whole book (the range shows how much "
             f"books differed in testing). Encoding time is only the final text-encoding step, after all "
             f"pages are processed.")
    if result.get("machine_busy"):
        intro += ("\n\nNote: a conversion was running during this test, competing for the processor, so the "
                  "times are probably overstated (the sizes are unaffected). For accurate times, run the test "
                  "while nothing else is converting.")
    msg = ttk.Label(body, text=intro, justify="left", wraplength=620)
    msg.pack(anchor="w", fill="x")
    table = ttk.Frame(body)
    table.pack(fill="x", pady=(12, 8))
    for c, head in enumerate(("", "Setting", "Text size", "Encoding time")):
        ttk.Label(table, text=head, font=("Segoe UI", 9, "bold")).grid(row=0, column=c, sticky="w", padx=(0, 18))
    choice = tk.StringVar(value=result["recommended"])
    fmt = advisor._fmt_time
    for r, row in enumerate(result["rows"], start=1):
        lo, hi = row["bytes_range"]
        tlo, thi = row["seconds_range"]
        rec = row["key"] == result["recommended"]
        font = ("Segoe UI", 9, "bold") if rec else None
        ttk.Radiobutton(table, variable=choice, value=row["key"]).grid(row=r, column=0, sticky="w")
        ttk.Label(table, text=row["title"] + ("  (recommended)" if rec else ""), font=font).grid(
            row=r, column=1, sticky="w", padx=(0, 18))
        ttk.Label(table, text=f"~{row['bytes'] / 1e6:.1f} MB  ({lo / 1e6:.1f}-{hi / 1e6:.1f})", font=font).grid(
            row=r, column=2, sticky="w", padx=(0, 18))
        ttk.Label(table, text=f"~{fmt(row['seconds'])}  ({fmt(tlo)}-{fmt(thi)})", font=font).grid(
            row=r, column=3, sticky="w")

    buttons = ttk.Frame(body)
    buttons.pack(fill="x", pady=(6, 0))

    def use_selected():
        row = next(x for x in result["rows"] if x["key"] == choice.get())
        tab.apply_text_compression(row["chunk"], row["key"] == "one")
        tab.app._append_log(f"Text compression: set to \"{row['title']}\" for {result['book_label']} "
                            f"(projected ~{row['bytes'] / 1e6:.1f} MB text, ~{fmt(row['seconds'])} encoding).")
        win.destroy()

    ttk.Button(buttons, text="Use this setting", command=use_selected).pack(side="right")
    ttk.Button(buttons, text="Close", command=win.destroy).pack(side="right", padx=(0, 8))
    win.update_idletasks()
    px, py = tab.winfo_toplevel().winfo_rootx(), tab.winfo_toplevel().winfo_rooty()
    win.geometry(f"+{px + 60}+{py + 60}")


PREVIEW_FRAME_PX = 300


class SyncedPreviews:
    """The comparison tiles of the recommendation dialog: the same sample
    window as the scan and as each route renders it. Zoomed out, every tile
    shows the whole window. Clicking a tile zooms ALL tiles onto the same
    spot at 1:1 scan pixels (the scan tile's own pixels map 1:1 to the
    screen; lower-resolution routes are enlarged to the same area, which is
    exactly where their losses become visible); dragging pans them together;
    a click without dragging zooms back out."""

    def __init__(self, labels):
        from PIL import Image as PILImage, ImageTk
        self._pil, self._tk = PILImage, ImageTk
        self.labels = labels            # route key -> ttk.Label
        self.sample = None
        self.zoomed = False
        self.center = (0.5, 0.5)        # zoom centre, as a fraction of the window
        self._press = None
        self._moved = False
        self._photos = {}
        for lab in labels.values():
            lab.bind("<ButtonPress-1>", self._on_press)
            lab.bind("<B1-Motion>", self._on_drag)
            lab.bind("<ButtonRelease-1>", self._on_release)

    @property
    def zoom_span(self):
        """Fraction of the window visible when zoomed (1:1 scan pixels)."""
        w = self.sample["arrays"]["original"].shape[1]
        return min(1.0, PREVIEW_FRAME_PX / float(w))

    def show(self, sample):
        self.sample, self.zoomed, self.center = sample, False, (0.5, 0.5)
        can_zoom = self.zoom_span < 0.999
        for lab in self.labels.values():
            lab.configure(cursor="hand2" if can_zoom else "")
        self.render()

    def _view(self, arr):
        import cv2  # lazy: the GUI must start even before the core packages are installed
        h, w = arr.shape[:2]
        if self.zoomed:
            span = self.zoom_span
            cu = min(max(self.center[0], span / 2), 1 - span / 2)
            cv = min(max(self.center[1], span / 2), 1 - span / 2)
            x0, x1 = (cu - span / 2) * w, (cu + span / 2) * w
            y0, y1 = (cv - span / 2) * h, (cv + span / 2) * h
            arr = arr[int(y0):max(int(y0) + 1, int(round(y1))), int(x0):max(int(x0) + 1, int(round(x1)))]
        interp = cv2.INTER_AREA if arr.shape[1] > PREVIEW_FRAME_PX else cv2.INTER_CUBIC
        return cv2.resize(arr, (PREVIEW_FRAME_PX, PREVIEW_FRAME_PX), interpolation=interp)

    def render(self):
        import numpy as np
        for key, lab in self.labels.items():
            arr = self.sample["arrays"].get(key)
            if arr is None:
                continue
            photo = self._tk.PhotoImage(self._pil.fromarray(np.ascontiguousarray(self._view(arr))))
            self._photos[key] = photo
            lab.configure(image=photo)

    def _on_press(self, e):
        self._press, self._moved = (e.x, e.y), False
        if not self.zoomed and self.zoom_span < 0.999:
            self.zoomed = True
            self.center = (e.x / PREVIEW_FRAME_PX, e.y / PREVIEW_FRAME_PX)
            self._moved = True  # this press was the zoom-in, not a zoom-out click
            self.render()

    def _on_drag(self, e):
        if not self.zoomed or self._press is None:
            return
        dx, dy = e.x - self._press[0], e.y - self._press[1]
        if abs(dx) + abs(dy) < 1:
            return
        self._moved = True
        span = self.zoom_span
        cu = self.center[0] - dx / PREVIEW_FRAME_PX * span
        cv = self.center[1] - dy / PREVIEW_FRAME_PX * span
        self.center = (min(max(cu, span / 2), 1 - span / 2), min(max(cv, span / 2), 1 - span / 2))
        self._press = (e.x, e.y)
        self.render()

    def _on_release(self, _e):
        if self.zoomed and not self._moved:
            self.zoomed = False
            self.render()
        self._press = None


def ask_analysis_pages(tab, n_pages, last=None):
    """Hybrid "Analyze & recommend...": which pages to look at (user, 2026-11-15: the full analysis
    took 8 minutes on a big scan). Modal. Returns ("variety", None), ("page", number) or
    ("random", how_many), or None when cancelled. `last` is the previous answer."""
    last = last or ("variety", None)
    top = tab.winfo_toplevel()
    win = tk.Toplevel(tab)
    win.title("Analyze & recommend -- which pages?")
    win.transient(top)
    win.resizable(False, False)
    body = ttk.Frame(win, padding=14)
    body.pack(fill="both", expand=True)
    of_book = f" of {n_pages}" if n_pages else ""
    ttk.Label(body, text="Every choice gives the same comparison: the scan beside each compression "
                         "setting, so you can pick the one that looks best.",
              justify="left", wraplength=520).pack(anchor="w", pady=(0, 10))

    mode = tk.StringVar(value=last[0])
    page_var = tk.StringVar(value=str(last[1]) if last[0] == "page" else "1")
    count_var = tk.StringVar(value=str(last[1]) if last[0] == "random" else "3")

    r1 = ttk.Frame(body)
    r1.pack(fill="x", anchor="w")
    ttk.Radiobutton(r1, text="Pages chosen for variety", variable=mode,
                    value="variety").pack(anchor="w")
    ttk.Label(r1, text="About 12 pages picked for how much their pictures differ; five comparison areas "
                       "with different colour distribution and detail; size projected for the whole book. "
                       "The slowest -- several minutes on a big scan.",
              foreground="#555555", justify="left", wraplength=500).pack(anchor="w", padx=(22, 0), pady=(0, 8))

    r2 = ttk.Frame(body)
    r2.pack(fill="x", anchor="w", pady=(0, 8))
    ttk.Radiobutton(r2, text="One page:", variable=mode, value="page").pack(side="left")
    page_entry = ttk.Entry(r2, textvariable=page_var, width=7)
    page_entry.pack(side="left", padx=(6, 4))
    ttk.Label(r2, text=f"{of_book.strip()}  -- seconds; the page needs a picture on it").pack(side="left")

    r3 = ttk.Frame(body)
    r3.pack(fill="x", anchor="w", pady=(0, 8))
    ttk.Radiobutton(r3, text="Random pages:", variable=mode, value="random").pack(side="left")
    count_entry = ttk.Entry(r3, textvariable=count_var, width=4)
    count_entry.pack(side="left", padx=(6, 4))
    ttk.Label(r3, text="pages, drawn from the picture-heavier half of the book").pack(side="left")

    ttk.Label(body, text="With one page or a few, the whole-book sizes are rough; judge by the pictures.",
              foreground="#555555").pack(anchor="w", pady=(0, 6))

    answer = []

    def ok():
        m = mode.get()
        if m == "variety":
            answer.append(("variety", None))
        elif m == "page":
            try:
                n = int(page_var.get().strip())
                if n < 1 or (n_pages and n > n_pages):
                    raise ValueError
            except ValueError:
                messagebox.showerror("Which page?", "Type a page number" +
                                     (f" from 1 to {n_pages}." if n_pages else "."), parent=win)
                return
            answer.append(("page", n))
        else:
            try:
                n = int(count_var.get().strip())
                if n < 1 or n > 30 or (n_pages and n > n_pages):
                    raise ValueError
            except ValueError:
                messagebox.showerror("How many pages?", "Type how many random pages to analyze (1 to 30).",
                                     parent=win)
                return
            answer.append(("random", n))
        win.destroy()

    for var, radio in ((page_var, "page"), (count_var, "random")):
        var.trace_add("write", lambda *_a, r=radio: mode.set(r))
    page_entry.bind("<FocusIn>", lambda _e: mode.set("page"))
    count_entry.bind("<FocusIn>", lambda _e: mode.set("random"))

    buttons = ttk.Frame(body)
    buttons.pack(fill="x", pady=(8, 0))
    ttk.Button(buttons, text="OK", command=ok).pack(side="right")
    ttk.Button(buttons, text="Cancel", command=win.destroy).pack(side="right", padx=(0, 8))
    win.bind("<Return>", lambda _e: ok())
    win.bind("<Escape>", lambda _e: win.destroy())
    win.update_idletasks()
    win.geometry(f"+{top.winfo_rootx() + 80}+{top.winfo_rooty() + 80}")
    win.grab_set()
    tab.wait_window(win)
    return answer[0] if answer else None


def show_recommendations(tab, result, advisor):
    """Results of hybrid_advisor.analyze: the reasoning, a dropdown of sample
    areas, then one column per route (projected size, settings, preview)
    plus the scan itself for reference. Choosing a route and "Use selected
    setting" fills in the tab's Image options (tab.apply_advisor_route) --
    nothing runs."""
    win = tk.Toplevel(tab)
    win.title(f"Recommended picture settings -- {result['book_label']}")
    win.transient(tab.winfo_toplevel())
    body = ttk.Frame(win, padding=14)
    body.pack(fill="both", expand=True)

    reasoning = ttk.Label(body, text=result["reasoning"], justify="left", wraplength=1100)
    reasoning.pack(anchor="w", fill="x")
    reasoning.bind("<Configure>", lambda e: reasoning.configure(wraplength=max(300, e.width - 4)))
    if result.get("errors"):
        ttk.Label(body, text=f"({len(result['errors'])} sampled page(s) couldn't be analyzed and were skipped.)",
                  foreground="#a05000").pack(anchor="w", pady=(4, 0))

    samples = result.get("samples") or []
    pick_row = ttk.Frame(body)
    pick_row.pack(fill="x", pady=(12, 0))
    sample_names = [f"{i + 1}. {smp['label']} (page {smp['page']})" for i, smp in enumerate(samples)]
    sample_var = tk.StringVar(value=sample_names[0] if sample_names else "")
    if samples:
        ttk.Label(pick_row, text="Sample area:").pack(side="left")
        ttk.Combobox(pick_row, textvariable=sample_var, values=sample_names, state="readonly",
                     width=40).pack(side="left", padx=(6, 0))
        ttk.Label(pick_row, text="Click a preview to zoom all of them to that spot at 1:1 -- drag to pan, "
                                 "click again to zoom out.",
                  foreground="#555555").pack(side="left", padx=(16, 0))

    cards = ttk.Frame(body)
    cards.pack(fill="x", pady=(8, 8))
    tile_labels = {}

    def tile(parent, key):
        if samples:
            lab = ttk.Label(parent, borderwidth=0)
            lab.pack(pady=(6, 0))
            tile_labels[key] = lab

    ref = ttk.LabelFrame(cards, text="Scan")
    ref.grid(row=0, column=0, sticky="nsew", padx=(0, 8))
    scan_note = ttk.Label(ref, text="", justify="left")
    scan_note.pack(anchor="w", padx=6, pady=(4, 0))
    tile(ref, "original")

    choice = tk.StringVar(value="balanced")
    for col, route in enumerate(result["routes"], start=1):
        card = ttk.LabelFrame(cards, text=route["title"])
        card.grid(row=0, column=col, sticky="nsew", padx=(0, 8))
        size_mb = route["total_bytes"] / 1e6
        ttk.Label(card, text=f"~{size_mb:.0f} MB", font=("Segoe UI", 16, "bold")).pack(anchor="w", padx=6, pady=(4, 0))
        ttk.Label(card, text=(f"pictures {route['photo_bytes'] / 1e6:.0f} MB, text {route['text_bytes'] / 1e6:.0f} MB, "
                              f"other {route['other_bytes'] / 1e6:.0f} MB"),
                  foreground="#555555").pack(anchor="w", padx=6)
        ttk.Label(card, text=advisor.route_settings_text(route, result["native_dpi"])).pack(anchor="w", padx=6, pady=(2, 0))
        tile(card, route["key"])
        if route["key"] != "current":
            ttk.Radiobutton(card, text="Choose this", variable=choice, value=route["key"]).pack(anchor="w", padx=6, pady=6)
        else:
            ttk.Label(card, text="(for comparison)", foreground="#555555").pack(anchor="w", padx=6, pady=6)

    if samples:
        previews = SyncedPreviews(tile_labels)
        win._previews = previews  # keep alive with the window

        def show_sample(*_):
            smp = samples[sample_names.index(sample_var.get())]
            scan_note.configure(text=f"{smp['inches']:.1f} x {smp['inches']:.1f} inch area of page {smp['page']},\n"
                                     f"as scanned ({smp['dpi']:.0f} dpi), before any\nresizing or compression.")
            previews.show(smp)

        sample_var.trace_add("write", show_sample)
        show_sample()

    buttons = ttk.Frame(body)
    buttons.pack(fill="x", pady=(6, 0))

    def use_selected():
        route = next(r for r in result["routes"] if r["key"] == choice.get())
        tab.apply_advisor_route(route)
        tab.app._append_log(f"Analyze & recommend: applied \"{route['title']}\" -- "
                            f"{advisor.route_settings_text(route, result['native_dpi'])} "
                            f"(projected ~{route['total_bytes'] / 1e6:.0f} MB for {result['book_label']}).")
        win.destroy()

    ttk.Button(buttons, text="Use selected setting", command=use_selected).pack(side="right")
    ttk.Button(buttons, text="Close", command=win.destroy).pack(side="right", padx=(0, 8))
    win.update_idletasks()
    px, py = tab.winfo_toplevel().winfo_rootx(), tab.winfo_toplevel().winfo_rooty()
    win.geometry(f"+{px + 30}+{py + 30}")


PDF_PICK_LIMIT = 100        # a folder with more PDFs than this isn't listed: too long to choose from


def pdfs_in_folder(folder, recursive):
    """The PDFs a run would take from this folder (this program's own outputs left out), sorted;
    subfolders too when `recursive`. Stops a little past PDF_PICK_LIMIT."""
    found = []
    if recursive:
        for root, dirs, files in os.walk(folder):
            dirs.sort()
            found += [os.path.join(root, f) for f in sorted(files)
                      if f.lower().endswith(".pdf") and not psp.is_output_pdf(f)]
            if len(found) > PDF_PICK_LIMIT:
                break
    else:
        found = [os.path.join(folder, f) for f in sorted(os.listdir(folder))
                 if f.lower().endswith(".pdf") and not psp.is_output_pdf(f)]
    return found


def ask_pdf_choice(tab, folder, pdfs, title="Choose a PDF"):
    """A list of `pdfs` (paths inside `folder`) to pick one from. Returns the path, or None."""
    top = tab.winfo_toplevel()
    win = tk.Toplevel(tab)
    win.title(title)
    win.transient(top)
    body = ttk.Frame(win, padding=12)
    body.pack(fill="both", expand=True)
    ttk.Label(body, text=f"This folder has {len(pdfs)} PDFs. Choose the one to look at:").pack(anchor="w")
    holder = ttk.Frame(body)
    holder.pack(fill="both", expand=True, pady=(8, 8))
    names = [os.path.relpath(p, folder) for p in pdfs]
    lb = tk.Listbox(holder, height=min(18, max(6, len(names))), width=max(50, min(110, max(len(n) for n in names) + 2)),
                    exportselection=False, activestyle="dotbox")
    sb = ttk.Scrollbar(holder, orient="vertical", command=lb.yview)
    lb.configure(yscrollcommand=sb.set)
    lb.pack(side="left", fill="both", expand=True)
    sb.pack(side="right", fill="y")
    for n in names:
        lb.insert("end", n)
    lb.selection_set(0)
    lb.focus_set()
    answer = []

    def ok(_e=None):
        sel = lb.curselection()
        if sel:
            answer.append(pdfs[sel[0]])
            win.destroy()

    lb.bind("<Double-Button-1>", ok)
    win.bind("<Return>", ok)
    win.bind("<Escape>", lambda _e: win.destroy())
    buttons = ttk.Frame(body)
    buttons.pack(fill="x")
    ttk.Button(buttons, text="OK", command=ok).pack(side="right")
    ttk.Button(buttons, text="Cancel", command=win.destroy).pack(side="right", padx=(0, 8))
    win.update_idletasks()
    win.geometry(f"+{top.winfo_rootx() + 60}+{top.winfo_rooty() + 60}")
    win.grab_set()
    tab.wait_window(win)
    return answer[0] if answer else None


def show_dirt_preview(tab):
    """Mono tab, "Preview a page...": one page of the tab's input as scanned
    and as the "Page dirt" setting would turn it black and white, side by
    side, with the slider right there. Only the thresholding is shown (no
    deskew, crop or speck removal). "Use this setting" puts the number on
    the tab; nothing runs."""
    import queue
    import threading
    input_path = tab.input_var.get().strip()
    if not input_path or not os.path.exists(input_path):
        messagebox.showerror("Preview", "Choose an input file or folder first.")
        return
    try:
        import cv2
        import numpy as np
        from PIL import Image as PILImage, ImageTk
        pages = psp.find_preview_pages(input_path)
    except Exception as e:
        messagebox.showerror("Preview", f"Couldn't open the input:\n{e}")
        return
    if not pages and os.path.isdir(input_path):
        # a folder of PDFs: pick the one to look at
        folder = input_path
        pdfs = pdfs_in_folder(folder, tab.recursive_var.get())
        if len(pdfs) > PDF_PICK_LIMIT:
            messagebox.showinfo("Preview", f"This folder has more than {PDF_PICK_LIMIT} PDFs -- too many to list. "
                                           "Choose one PDF (or a folder with fewer) as the input to preview.")
            return
        if pdfs:
            input_path = pdfs[0] if len(pdfs) == 1 else ask_pdf_choice(tab, folder, pdfs, "Page dirt -- choose a PDF")
            if input_path is None:
                return
            try:
                pages = psp.find_preview_pages(input_path)
            except Exception as e:
                messagebox.showerror("Preview", f"Couldn't open the input:\n{e}")
                return
    if not pages:
        messagebox.showinfo("Preview", "The preview works on a folder of page images, a folder of PDFs, or a PDF.")
        return
    count = len(pages[1]) if pages[0] == "images" else int(pages[1])

    win = tk.Toplevel(tab)
    win.title("Page dirt -- preview" + (f" -- {os.path.basename(input_path)}" if pages[0] == "pdf" else ""))
    win.transient(tab.winfo_toplevel())
    body = ttk.Frame(win, padding=12)
    body.pack(fill="both", expand=True)
    frame_h = int(max(360, min(760, win.winfo_screenheight() - 330)))
    frame_w = int(max(300, min(560, (win.winfo_screenwidth() - 120) // 2)))

    top = ttk.Frame(body)
    top.pack(fill="x")
    first = parse_page_range(tab.page_range.get())
    page_var = tk.StringVar(value=str(min(count, (first.start + 1) if first is not None else 1)))
    ttk.Label(top, text="Page:").pack(side="left")
    spin = ttk.Spinbox(top, from_=1, to=count, textvariable=page_var, width=6)
    spin.pack(side="left", padx=(4, 0))
    ttk.Label(top, text=f"of {count}").pack(side="left", padx=(4, 0))
    ttk.Label(top, text="Page dirt:").pack(side="left", padx=(24, 0))
    level_var = tk.IntVar(value=int(tab.mono_dirt_var.get()))
    tk.Scale(top, from_=0, to=10, resolution=1, orient="horizontal", length=220,
             variable=level_var, showvalue=True).pack(side="left", padx=(6, 0))
    ttk.Label(top, text="Click a page to zoom both to that spot -- drag to move, click again to zoom out.",
              foreground="#555555").pack(side="left", padx=(20, 0))

    tiles = ttk.Frame(body)
    tiles.pack(pady=(8, 4))
    labels = {}
    for col, (key, title) in enumerate((("scan", "Scan"), ("result", "Black and white"))):
        box = ttk.LabelFrame(tiles, text=title)
        box.grid(row=0, column=col, padx=(0, 8), sticky="n")
        holder = tk.Frame(box, width=frame_w, height=frame_h)
        holder.pack_propagate(False)
        holder.pack(padx=4, pady=4)
        lab = tk.Label(holder, borderwidth=0, anchor="nw", cursor="hand2")
        lab.pack(fill="both", expand=True)
        labels[key] = lab
    status = ttk.Label(body, text="", foreground="#555555")
    status.pack(anchor="w")

    state = dict(gray=None, page=None, arrays=None, seq=0, zoomed=False, center=(0.5, 0.5),
                 press=None, moved=False, photos={}, timer=None, fit=1.0, closed=False)
    results = queue.Queue()

    def view(arr):
        h, w = arr.shape[:2]
        if state["zoomed"]:
            cw, ch = min(frame_w, w), min(frame_h, h)
            x0 = int(min(max(state["center"][0] * w - cw / 2, 0), w - cw))
            y0 = int(min(max(state["center"][1] * h - ch / 2, 0), h - ch))
            return arr[y0:y0 + ch, x0:x0 + cw]
        scale = min(frame_w / w, frame_h / h, 1.0)
        state["fit"] = scale
        if scale >= 1.0:
            return arr
        return cv2.resize(arr, (max(1, int(w * scale)), max(1, int(h * scale))), interpolation=cv2.INTER_AREA)

    def render():
        if state["arrays"] is None:
            return
        for key, lab in labels.items():
            photo = ImageTk.PhotoImage(PILImage.fromarray(np.ascontiguousarray(view(state["arrays"][key]))))
            state["photos"][key] = photo
            lab.configure(image=photo)

    def on_press(e):
        if state["arrays"] is None:
            return
        state["press"], state["moved"] = (e.x, e.y), False
        if not state["zoomed"]:
            h, w = state["arrays"]["scan"].shape[:2]
            state["center"] = (min(1.0, e.x / max(1.0, w * state["fit"])),
                               min(1.0, e.y / max(1.0, h * state["fit"])))
            state["zoomed"], state["moved"] = True, True   # this press zoomed in
            render()

    def on_drag(e):
        if not state["zoomed"] or state["press"] is None or state["arrays"] is None:
            return
        dx, dy = e.x - state["press"][0], e.y - state["press"][1]
        if abs(dx) + abs(dy) < 1:
            return
        h, w = state["arrays"]["scan"].shape[:2]
        half_w, half_h = min(frame_w, w) / 2.0 / w, min(frame_h, h) / 2.0 / h
        state["center"] = (min(max(state["center"][0] - dx / w, half_w), 1 - half_w),
                           min(max(state["center"][1] - dy / h, half_h), 1 - half_h))
        state["press"], state["moved"] = (e.x, e.y), True
        render()

    def on_release(_e):
        if state["zoomed"] and not state["moved"]:
            state["zoomed"] = False
            render()
        state["press"] = None

    for lab in labels.values():
        lab.bind("<ButtonPress-1>", on_press)
        lab.bind("<B1-Motion>", on_drag)
        lab.bind("<ButtonRelease-1>", on_release)

    def start():
        state["timer"] = None
        try:
            number = int(page_var.get())
        except ValueError:
            return
        number = max(1, min(count, number))
        level = int(level_var.get())
        x_height = parse_x_height(tab.x_height.get())
        state["seq"] += 1
        seq = state["seq"]
        cached = state["gray"] if state["page"] == number else None
        status.configure(text=f"Working on page {number}...")

        def work():
            try:
                gray = cached if cached is not None else psp.load_preview_gray(input_path, pages, number)
                shown, bilevel = psp.preview_mono_threshold(gray, level, x_height)
                results.put((seq, number, level, gray, shown, bilevel, None))
            except Exception as e:
                results.put((seq, number, level, None, None, None, str(e)))

        threading.Thread(target=work, daemon=True).start()

    def request(*_):
        if state["closed"]:
            return
        if state["timer"] is not None:
            win.after_cancel(state["timer"])
        state["timer"] = win.after(300, start)

    def poll():
        if state["closed"]:
            return
        try:
            while True:
                seq, number, level, gray, shown, bilevel, err = results.get_nowait()
                if gray is not None:
                    if state["page"] != number:
                        state["zoomed"] = False        # a new page opens whole
                    state["gray"], state["page"] = gray, number
                if seq != state["seq"]:
                    continue                           # an older request: overtaken
                if err:
                    status.configure(text=f"Couldn't preview page {number}: {err}")
                    continue
                state["arrays"] = {"scan": shown, "result": bilevel}
                name = (os.path.basename(pages[1][number - 1]) + " -- ") if pages[0] == "images" else ""
                status.configure(text=f"{name}page {number} at dirt {level}: "
                                      f"{float((bilevel == 0).mean()):.1%} of the page comes out black. "
                                      "Thresholding only -- no deskew, crop or speck removal"
                                      + (", and pictures are shown thresholded too (a run keeps them as "
                                         "pictures)." if tab.mode != "mono" else "."))
                render()
        except queue.Empty:
            pass
        win.after(120, poll)

    def close():
        state["closed"] = True
        win.destroy()

    def use_setting():
        tab.mono_dirt_var.set(int(level_var.get()))
        close()

    buttons = ttk.Frame(body)
    buttons.pack(fill="x", pady=(6, 0))
    ttk.Button(buttons, text="Use this setting", command=use_setting).pack(side="right")
    ttk.Button(buttons, text="Close", command=close).pack(side="right", padx=(0, 8))
    win.protocol("WM_DELETE_WINDOW", close)
    page_var.trace_add("write", request)
    level_var.trace_add("write", request)
    win.update_idletasks()
    px, py = tab.winfo_toplevel().winfo_rootx(), tab.winfo_toplevel().winfo_rooty()
    win.geometry(f"+{px + 30}+{max(0, py - 20)}")
    poll()
    start()


class LabeledEntry(ttk.Frame):
    def __init__(self, parent, label, default="", width=12, tooltip=None):
        super().__init__(parent)
        ttk.Label(self, text=label).pack(side="left")
        self.var = tk.StringVar(value=str(default))
        entry = ttk.Entry(self, textvariable=self.var, width=width)
        entry.pack(side="left", padx=(4, 0))
        if tooltip:
            help_icon(self, tooltip)

    def get(self):
        return self.var.get().strip()

    def set_enabled(self, enabled):
        state = "normal" if enabled else "disabled"
        for child in self.winfo_children():
            if isinstance(child, ttk.Entry):
                child.configure(state=state)


GROUP_BORDER_COLOR = "#7a7a7a"


def style_group_boxes(root):
    """Darker, clearly visible borders (and bold titles) for every
    LabelFrame -- the native Windows ("vista") theme draws its LabelFrame
    border in a very faint grey that ignores bordercolor entirely, so the
    border ELEMENT alone is borrowed from the "clam" theme (which does
    honor it) while everything else keeps the native look."""
    style = ttk.Style(root)
    try:
        style.element_create("Group.Labelframe.border", "from", "clam", "Labelframe.border")
    except tk.TclError:
        return  # element already exists or clam unavailable -- keep the native look
    style.layout("TLabelframe", [("Group.Labelframe.border", {"sticky": "nswe"})])
    style.configure("TLabelframe", bordercolor=GROUP_BORDER_COLOR, lightcolor=GROUP_BORDER_COLOR,
                    darkcolor=GROUP_BORDER_COLOR, relief="solid", borderwidth=1)
    style.configure("TLabelframe.Label", font=("Segoe UI", 9, "bold"))


def style_disabled_text(root):
    """Text of a greyed-out label, tick box or radio button is grey too (the native theme leaves it
    dark, so a stage set to AUTO or OFF barely looked different)."""
    style = ttk.Style(root)
    for name in ("TLabel", "TCheckbutton", "TRadiobutton", "TButton", "TEntry", "TCombobox", "TSpinbox"):
        style.map(name, foreground=[("disabled", "#9a9a9a")])


def style_scrollbars(root):
    """More prominent scrollbars: the native "vista" ones are a thin,
    pale thumb on a near-invisible trough. Same trick as
    style_group_boxes -- the scrollbar ELEMENTS are borrowed from "clam",
    which honors thumb/trough/arrow colors and size, for every
    ttk.Scrollbar in the app (options panes, log, queue)."""
    style = ttk.Style(root)
    try:
        for orient, arrows in (("Vertical", ("uparrow", "downarrow")),
                               ("Horizontal", ("leftarrow", "rightarrow"))):
            for part in ("trough", "thumb") + arrows:
                style.element_create(f"Bold.{orient}.Scrollbar.{part}", "from", "clam",
                                     f"{orient}.Scrollbar.{part}")
    except tk.TclError:
        return
    style.layout("Vertical.TScrollbar", [("Bold.Vertical.Scrollbar.trough", {"sticky": "ns", "children": [
        ("Bold.Vertical.Scrollbar.uparrow", {"side": "top", "sticky": ""}),
        ("Bold.Vertical.Scrollbar.downarrow", {"side": "bottom", "sticky": ""}),
        ("Bold.Vertical.Scrollbar.thumb", {"sticky": "nswe"})]})])
    style.layout("Horizontal.TScrollbar", [("Bold.Horizontal.Scrollbar.trough", {"sticky": "we", "children": [
        ("Bold.Horizontal.Scrollbar.leftarrow", {"side": "left", "sticky": ""}),
        ("Bold.Horizontal.Scrollbar.rightarrow", {"side": "right", "sticky": ""}),
        ("Bold.Horizontal.Scrollbar.thumb", {"sticky": "nswe"})]})])
    arrow_px = max(14, round(root.winfo_fpixels("1i") / 96 * 15))
    style.configure("TScrollbar", background="#9a9a9a", troughcolor="#dcdcdc", bordercolor="#707070",
                    lightcolor="#b0b0b0", darkcolor="#808080", arrowcolor="#303030", arrowsize=arrow_px,
                    gripcount=0)
    style.map("TScrollbar", background=[("pressed", "#5f5f5f"), ("active", "#7c7c7c")])


def _screen_work_area(root):
    """(x, y, width, height) of the usable desktop area -- the screen
    minus the taskbar -- in the same pixels Tk uses. Falls back to the
    whole screen where the Windows API isn't available."""
    try:
        import ctypes
        from ctypes import wintypes
        rect = wintypes.RECT()
        if ctypes.windll.user32.SystemParametersInfoW(0x0030, 0, ctypes.byref(rect), 0):  # SPI_GETWORKAREA
            return rect.left, rect.top, rect.right - rect.left, rect.bottom - rect.top
    except Exception:
        pass
    return 0, 0, root.winfo_screenwidth(), root.winfo_screenheight()


JBIG2_THRESHOLD_MODES = ["Auto (by letter size)", "Manual"]


def jbig2_threshold_value(text, default=0.85):
    """A typed threshold ("0.85"; also an older saved choice like "0.88 - balanced"),
    kept between 0.5 and 1.0."""
    try:
        return min(1.0, max(0.5, float(str(text).split()[0])))
    except (ValueError, IndexError):
        return default


class FlowGroup(ttk.Frame):
    """A titled group box whose rows flow left-to-right and wrap onto the
    next line when the window is too narrow, instead of stacking one row
    per line and leaving most of the width empty.

    Drop-in for `ttk.LabelFrame(outer, text=...)`: build rows exactly as
    before (`row = ttk.Frame(group); row.pack(...)`) -- once the event
    loop is idle, every packed row is taken over and positioned with
    place(), re-flowed on every width change. A row holding a child
    packed with expand=True (the input path Entry) is meant to stretch,
    so it keeps a full line of its own. `.pack()` on this object packs
    the outer LabelFrame."""

    HGAP, VGAP, PADX, PADY = 26, 6, 6, 5

    def __init__(self, parent, text):
        self.box = ttk.LabelFrame(parent, text=text)
        super().__init__(self.box)
        ttk.Frame.pack(self, fill="x", expand=True)
        self._items = None
        self._laid_out_width = None
        self._sizes = None       # row sizes held fixed while App._pick_default_width searches
        self.headings = set()    # category headings already added (ProcessTab._row)
        self.bind("<Configure>", self._on_configure)
        self.after_idle(self._adopt_rows)

    def pack(self, **kw):
        self.box.pack(**kw)

    pack_configure = pack

    def _adopt_rows(self):
        items = []
        # In flow_order where rows have one (ProcessTab._row), else as packed
        for row in sorted(self.pack_slaves(), key=lambda r: getattr(r, "flow_order", (0, 0))):
            row.pack_forget()
            full = any(c.winfo_manager() == "pack" and str(c.pack_info().get("expand")) in ("1", "True", "true")
                       for c in row.winfo_children())
            items.append((row, full))
        self._items = items
        self._relayout()

    def _on_configure(self, event):
        if self._items is not None and event.width != self._laid_out_width:
            self._relayout()

    def _layout(self, width):
        """Row positions at `width`: ([(row, x, y, full)], total_height, n_lines)."""
        placed, lines = [], 0
        x, y, line_h = self.PADX, self.PADY, 0
        for row, full in self._items or []:
            rw, rh = (self._sizes or {}).get(row) or (row.winfo_reqwidth(), row.winfo_reqheight())
            if full or (x > self.PADX and x + rw > width - self.PADX):
                if x > self.PADX:
                    y += line_h + self.VGAP
                x, line_h = self.PADX, 0
            if x == self.PADX:
                lines += 1
            placed.append((row, x, y, full))
            if full:
                y += rh + self.VGAP
                continue
            x += rw + self.HGAP
            line_h = max(line_h, rh)
        total = (y + line_h if x > self.PADX else y - self.VGAP) + self.PADY
        return placed, total, lines

    def lines_at(self, width):
        """How many lines the rows would need at `width` (nothing is moved)."""
        return self._layout(width)[2]

    def hold_sizes(self, hold):
        """Measure every row once and reuse that while `hold` -- the start-up width
        search asks lines_at for hundreds of widths, and asking Tk for each row's
        size every time took seconds (2026-10-25)."""
        self._sizes = ({row: (row.winfo_reqwidth(), row.winfo_reqheight()) for row, _f in self._items or []}
                       if hold else None)

    def _relayout(self):
        width = self.winfo_width()
        if width <= 1:
            width = self.box.winfo_width() or 800
        self._laid_out_width = width
        placed, total, _lines = self._layout(width)
        for row, x, y, full in placed:
            if full:
                row.place(x=x, y=y, width=max(1, width - 2 * self.PADX))
            else:
                row.place(x=x, y=y)
        self.configure(height=max(total, 1))


def parse_float_or_none(s, default=None):
    s = (s or "").strip()
    if not s:
        return default
    try:
        return float(s)
    except ValueError:
        return default


def parse_x_height(s):
    """The x-height box (Mono, Hybrid): a number -> resize the text to that height; empty
    (or anything else) -> None, keep: no page and no text layer is resized. There is no
    "auto" here (user, 2026-11-07) -- the Auto tab sets its own."""
    t = (s or "").strip().lower()
    try:
        value = float(t)
    except ValueError:
        return None
    return value if value > 0 else None


def parse_page_range(s):
    s = (s or "").strip()
    if not s:
        return None
    try:
        a, b = s.split("-")
        return range(int(a) - 1, int(b))
    except Exception:
        return None


def _margin_value(v):
    """A margin: whole pixels typed, or a negative number of letter heights (Auto)."""
    f = float(v or 0)
    return f if f < 0 else int(f)


def _to_bool(value):
    if isinstance(value, bool):
        return value
    return str(value).strip().lower() in ("1", "true", "yes", "on")


PRIORITY_DISPLAY = {"low": "Low (background)", "below_normal": "Below normal", "normal": "Normal"}


def descendant_pids(root_pid=None):
    """PIDs of every process started (directly or indirectly) by this one --
    the queue's and analyzer's worker processes, their page workers, and the
    jbig2/tesseract tools those launched."""
    root_pid = root_pid or os.getpid()
    children = {}
    try:
        if sys.platform.startswith("win"):
            import ctypes
            from ctypes import wintypes

            class PROCESSENTRY32W(ctypes.Structure):
                _fields_ = [("dwSize", wintypes.DWORD), ("cntUsage", wintypes.DWORD),
                            ("th32ProcessID", wintypes.DWORD), ("th32DefaultHeapID", ctypes.c_void_p),
                            ("th32ModuleID", wintypes.DWORD), ("cntThreads", wintypes.DWORD),
                            ("th32ParentProcessID", wintypes.DWORD), ("pcPriClassBase", ctypes.c_long),
                            ("dwFlags", wintypes.DWORD), ("szExeFile", ctypes.c_wchar * 260)]

            k32 = ctypes.windll.kernel32
            k32.CreateToolhelp32Snapshot.restype = wintypes.HANDLE
            snap = k32.CreateToolhelp32Snapshot(0x2, 0)  # TH32CS_SNAPPROCESS
            if snap in (None, wintypes.HANDLE(-1).value):
                return []
            try:
                entry = PROCESSENTRY32W()
                entry.dwSize = ctypes.sizeof(PROCESSENTRY32W)
                ok = k32.Process32FirstW(snap, ctypes.byref(entry))
                while ok:
                    children.setdefault(entry.th32ParentProcessID, []).append(entry.th32ProcessID)
                    ok = k32.Process32NextW(snap, ctypes.byref(entry))
            finally:
                k32.CloseHandle(snap)
        else:
            import psutil  # optional on Linux/macOS; without it only new workers are affected
            return [c.pid for c in psutil.Process(root_pid).children(recursive=True)]
    except Exception:
        return []
    found, todo = [], [root_pid]
    while todo:
        for child in children.get(todo.pop(), []):
            if child != root_pid and child not in found:
                found.append(child)
                todo.append(child)
    return found


_worker_job = None          # Windows job object that ends the app's workers when the app ends
_jobbed_pids = set()


def end_with_app(pid):
    """Windows: puts a worker process in a job that the system closes when
    this app's process ends, however it ends -- and with it every process
    in the job: the worker, and its page workers, jbig2 and tesseract runs
    started after it joined. Only workers, not the app itself, so a PDF
    viewer opened from the queue stays open. A no-op elsewhere."""
    global _worker_job
    if not sys.platform.startswith("win") or pid in _jobbed_pids:
        return
    try:
        import ctypes
        k32 = ctypes.windll.kernel32
        if _worker_job is None:
            class BASIC(ctypes.Structure):
                _fields_ = [("PerProcessUserTimeLimit", ctypes.c_int64), ("PerJobUserTimeLimit", ctypes.c_int64),
                            ("LimitFlags", ctypes.c_uint32), ("MinimumWorkingSetSize", ctypes.c_size_t),
                            ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", ctypes.c_uint32),
                            ("Affinity", ctypes.c_size_t), ("PriorityClass", ctypes.c_uint32),
                            ("SchedulingClass", ctypes.c_uint32)]

            class EXTENDED(ctypes.Structure):
                _fields_ = [("Basic", BASIC), ("IoInfo", ctypes.c_uint64 * 6),
                            ("ProcessMemoryLimit", ctypes.c_size_t), ("JobMemoryLimit", ctypes.c_size_t),
                            ("PeakProcessMemoryUsed", ctypes.c_size_t), ("PeakJobMemoryUsed", ctypes.c_size_t)]
            k32.CreateJobObjectW.restype = ctypes.c_void_p
            job = k32.CreateJobObjectW(None, None)
            if not job:
                return
            info = EXTENDED()
            info.Basic.LimitFlags = 0x2000   # JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
            k32.SetInformationJobObject(ctypes.c_void_p(job), 9, ctypes.byref(info), ctypes.sizeof(info))
            _worker_job = job                # never closed: the system closes it when the app ends
        k32.OpenProcess.restype = ctypes.c_void_p
        handle = k32.OpenProcess(0x0100 | 0x0001, False, int(pid))   # PROCESS_SET_QUOTA | PROCESS_TERMINATE
        if handle:
            try:
                if k32.AssignProcessToJobObject(ctypes.c_void_p(_worker_job), ctypes.c_void_p(handle)):
                    _jobbed_pids.add(pid)
            finally:
                k32.CloseHandle(ctypes.c_void_p(handle))
    except Exception:
        pass


def set_process_frozen(pid, frozen):
    """Suspends (frozen=True) or resumes a process as a whole -- every
    thread stops where it is and later carries on from exactly there, so
    it works in any step, including inside jbig2/tesseract. True on success."""
    try:
        if sys.platform.startswith("win"):
            import ctypes
            k32, ntdll = ctypes.windll.kernel32, ctypes.windll.ntdll
            handle = k32.OpenProcess(0x0800, False, int(pid))  # PROCESS_SUSPEND_RESUME
            if not handle:
                return False
            try:
                fn = ntdll.NtSuspendProcess if frozen else ntdll.NtResumeProcess
                return fn(handle) == 0
            finally:
                k32.CloseHandle(handle)
        import signal
        os.kill(int(pid), signal.SIGSTOP if frozen else signal.SIGCONT)
        return True
    except Exception:
        return False


# How far along a running book is, read from the lines it writes to the log.
# Rough on purpose: cleaning the pages counts as PAGE_STAGE_SHARE of a book,
# compressing the text (and writing) as the rest.
PAGE_STAGE_SHARE = 0.7
_RE_PAGE = re.compile(r"^(?:image|page) (\d+)/(\d+)")
_RE_ENCODE = re.compile(r"encoding (\d+) page\(s\) together(?: \(pages (\d+)-(\d+) of (\d+)\))?")
_RE_JBIG2 = re.compile(r"jbig2: page (\d+)/(\d+)")
_RE_ENCODED = re.compile(r"encoded \d+ page\(s\) together \(pages \d+-(\d+) of (\d+)\)")   # batches run at once
_RE_REDO_OCR = re.compile(r"^OCR: page (\d+)/(\d+)")   # OCR tab: reading is the whole job


class DocProgress:
    """Turns one book's log lines into a 0-1 estimate of how far along it is."""

    def __init__(self):
        self.frac = 0.0
        self._total = None
        self._batch = None   # (first page, pages in batch) of the encode running now

    def feed(self, line):
        line = line.lstrip(CONSOLE_ONLY_PREFIX).strip()
        m = _RE_REDO_OCR.match(line)
        if m:
            return self._set(0.97 * int(m.group(1)) / max(1, int(m.group(2))))
        m = _RE_PAGE.match(line)
        if m:
            n, total = int(m.group(1)), int(m.group(2))
            self._total = total
            return self._set(PAGE_STAGE_SHARE * (n - 1) / max(1, total))
        m = _RE_ENCODE.search(line)
        if m:
            size = int(m.group(1))
            first = int(m.group(2)) if m.group(2) else 1
            total = int(m.group(4)) if m.group(4) else size
            self._total = total
            self._batch = (first, size)
            return self._set(PAGE_STAGE_SHARE + (1 - PAGE_STAGE_SHARE) * 0.9 * (first - 1) / max(1, total))
        m = _RE_ENCODED.search(line)
        if m:
            done, total = int(m.group(1)), int(m.group(2))
            return self._set(PAGE_STAGE_SHARE + (1 - PAGE_STAGE_SHARE) * 0.9 * done / max(1, total))
        m = _RE_JBIG2.search(line)
        if m and self._batch and self._total:
            first, size = self._batch
            done = first - 1 + int(m.group(1)) * size / max(1, int(m.group(2)))
            return self._set(PAGE_STAGE_SHARE + (1 - PAGE_STAGE_SHARE) * 0.9 * done / self._total)
        return False

    def _set(self, frac):
        if frac > self.frac:
            self.frac = min(0.99, frac)
            return True
        return False


def count_book_pages(kind, path):
    """Pages in one queued book (a quick count -- the PDF's own page count,
    the number of images in a folder), or None."""
    try:
        if kind == "image_dir":
            return len(psp.find_image_files(path))
        if kind == "djvu":
            return int(psp.djvu_page_count(path))
        import fitz
        with fitz.open(path) as doc:
            return len(doc)
    except Exception:
        return None


def format_duration(seconds):
    m = int(round(seconds / 60.0))
    if m < 1:
        return "less than a minute"
    if m < 60:
        return f"about {m} min"
    h, m = divmod(m, 60)
    return f"about {h} h {m:02d} min" if h < 48 else f"about {round(h / 24)} days"


def queue_display_name(path, parts=3):
    """What the queue panel shows for a book: the last `parts` parts of its
    path (e.g. faust new > part two > out), whichever slashes were used -- a
    bare folder name is often meaningless ("out" is every ScanTailor output
    folder). Verified this was needed: a path typed with forward slashes and a
    trailing "/" (C:/temp/scans/faust new/part two/out/, from Browse Folder)
    produced an empty name, so that row showed the whole path while its
    neighbour showed just "out"."""
    norm = os.path.normpath(path)
    bits = [b for b in norm.split(os.sep) if b and not b.endswith(":")]
    return os.sep.join(bits[-parts:]) if bits else norm


def short_name(path):
    """Log-line prefix for a book: a file's name, or a folder's last two parts
    (two books' output folders are often both called "out", and their log
    lines interleave when they run in parallel), whichever slashes were used."""
    if os.path.isfile(path):
        return os.path.basename(path)
    return queue_display_name(path, 2)


def _clamp_parallel_jobs(value):
    """Coerces whatever's sitting in the "Parallel documents" field (a
    Spinbox lets someone type past its own arrows, and a hand-edited
    config.ini could contain anything) into a sane worker count: an
    integer from 1 up to this machine's own actual core count -- never
    more, since asking for more workers than there are cores can't help
    and just adds process-startup/scheduling overhead for nothing.
    Anything unparseable (blank, non-numeric) falls back to 1, the same
    "nothing changes unless you opt in" default the field itself starts
    at."""
    try:
        n = int(float(value))
    except (TypeError, ValueError):
        n = 1
    max_cores = multiprocessing.cpu_count() or 1
    return max(1, min(n, max_cores))


def read_config(parser):
    """config.ini is written as UTF-8 (save_config); it was read in the Windows code
    page, so every start garbled a non-English character in a saved path once more
    and the line doubled in size -- a Hybrid-tab path reached 15 KB, and a test copy
    of the file 496 MB, which froze the app at start (2026-10-25)."""
    try:
        parser.read(CONFIG_PATH, encoding="utf-8")
    except UnicodeDecodeError:          # an older file written in the code page
        parser.read(CONFIG_PATH)


def _unmangle(value):
    """Undoes that garbling (UTF-8 read as cp1252, any number of times) -- a real
    non-English name is not valid UTF-8 once encoded as cp1252, so it is left alone."""
    while not value.isascii():
        try:
            fixed = value.encode("cp1252").decode("utf-8")
        except UnicodeError:
            break
        if fixed == value:
            break
        value = fixed
    return value


def load_config_section(mode, hardcoded_defaults):
    """Merge config.ini's [mono]/[hybrid] section over the hardcoded
    defaults -- config wins for any key it has; a freshly-added field
    with no matching key in an older config.ini just falls back to its
    hardcoded default, so config.ini never needs migrating by hand."""
    values = dict(hardcoded_defaults)
    if os.path.isfile(CONFIG_PATH):
        parser = configparser.ConfigParser()
        try:
            read_config(parser)
            if parser.has_section(mode):
                for key in values:
                    if parser.has_option(mode, key):
                        values[key] = _unmangle(parser.get(mode, key))
                # One-time migration: the OCR checkbox used to be a plain
                # bool saved as "keep_ocr" ("True"/"False"). It's now a
                # three-way "ocr_mode" ("keep"/"create"/"none") -- an old
                # config.ini has "keep_ocr" but no "ocr_mode" at all (the
                # loop above left ocr_mode at its hardcoded default,
                # "keep", since "ocr_mode" isn't a key an old file has),
                # so translate the old key's value into the new one here,
                # once, rather than requiring anyone with an existing
                # config.ini to manually reselect this field. "create" was
                # never a possible value under the old checkbox, so only
                # "keep" (checked) vs. "none" (unchecked) need mapping.
                if not parser.has_option(mode, "ocr_mode") and parser.has_option(mode, "keep_ocr"):
                    values["ocr_mode"] = "keep" if _to_bool(parser.get(mode, "keep_ocr")) else "none"
        except (configparser.Error, OSError):
            pass
    # One-time migration: mono_force_flatten used to be a plain bool,
    # saved to config.ini (via configparser, which stringifies everything)
    # as the literal text "True"/"False". Since it added a third option
    # ("auto") it's now stored as the tri-state string itself ("text"/
    # "flatten"/"auto") instead -- an old config.ini's leftover "True"/
    # "False" text doesn't match any of those three, which would otherwise
    # show up as a broken-looking combobox selection and then fail
    # outright when passed through to the core script. Handled here,
    # once, rather than requiring anyone with an existing config.ini to
    # manually reset this field.
    if "mono_force_flatten" in values:
        raw = str(values["mono_force_flatten"]).strip().lower()
        if raw == "true":
            values["mono_force_flatten"] = "flatten"
        elif raw == "false":
            values["mono_force_flatten"] = "text"
    return values


# ==========================================================================
# Process PDF tab: stages (no widgets here; the tab and the tests both use these)
# ==========================================================================
# One tab, four stages, each MANUAL (the options in its box), AUTO (the app decides, for each
# book) or OFF (skipped). The page treatment in Stage 2 ("mono": the whole page becomes one
# black-and-white layer; "hybrid": black-and-white text, pictures kept as pictures) replaces
# the old Monochrome and Hybrid tabs.
STAGE_CODES = ("manual", "auto", "off")
STAGE_DISPLAY = {"manual": "MANUAL", "auto": "AUTO", "off": "OFF"}
STAGE_TITLES = {1: "Stage 1: Preprocessing", 2: "Stage 2: Graphical processing",
                3: "Stage 3: Compression", 4: "Stage 4: OCR"}

DPI_MODE_DISPLAY = {"metadata_first": "Estimate only if no DPI metadata exists",
                    "force_estimate": "Force estimate (override any existing DPI metadata)"}
TC_DISPLAY = {"one": "One dictionary per book", "chunks": "Chunks of"}
OCR_MODE_DISPLAY = {"keep": "Keep the old text layer",
                    "create": "Always make a new layer",
                    "check": "New layer only where old is poor",
                    "none": "Remove the old text layer, make none"}
TREATMENT_DISPLAY = {"mono": "Monochrome", "hybrid": "Text + pictures"}

# Factory values: what a fresh install shows, what "Reset to defaults" puts back, and what AUTO
# uses for every setting it does not decide from the book itself.
PROCESS_DEFAULTS = {
    "input_path": "",
    "recursive": "True",
    "keep_scratch_folders": "False",
    "stage1": "auto", "stage2": "auto", "stage3": "auto", "stage4": "auto",
    # Stage 1
    "page_range": "",
    "dpi_mode": "metadata_first",
    "assumed_page_size": "B5",
    "drop_duplicates": "False",
    "blank_pages": "pagination",
    "detect_covers": "True",
    "grey_pictures": "auto",
    # Stage 2
    "page_treatment": "hybrid",
    "mono_force_flatten": "auto",
    "hybrid_strategy": "flatten",
    "messy": "auto",
    "mono_dirt": "5",
    "remove_pencil": "False",
    "target_x_height": "",              # empty: the text keeps its own size
    "despeckle_max_px": "5",
    "near_text_max_px": "2",
    "do_deskew": "True",
    "deskew_lo": "0.2",
    "deskew_hi": "23",
    "auto_rotate": "True",
    "split_spreads": "auto",
    "detect_content_area": "True",
    "content_area_crop": "True",
    "extra_padding_px": "0",
    "page_size_mode": "uniform",
    "picture_pages": "edge",
    "convert_grayscale": "False",
    "auto_levels": "False",
    "auto_levels_black_cap": "70",
    "auto_levels_white_cap": "185",
    "auto_levels_curve": "1.0",
    "auto_levels_limit_curve": "True",
    # Stage 3
    "text_compression": "one",
    "text_chunk_pages": "60",
    "jbig2_threshold_mode": "Auto (by letter size)",
    "jbig2_threshold": "0.85",
    "photo_format": "jpg",
    "quality": "7",
    "do_downscale": "True",
    "downscale_mode": "dpi",
    "dpi_threshold": "300",
    "downscale_percent": "50",
    # Stage 4
    "ocr_mode": "check",
    "ocr_lang_auto": "True",
    "ocr_lang": "eng",
    "lang_scope": "book",
    "lang_choices": "",
}

AUTO_MARGIN_PX = -psp.AUTO_MARGIN_LETTER_HEIGHTS   # Auto: the margin round the content, 6-7 letters wide (a negative value is in letter heights; user, 2026-11-28)
AUTO_PICTURE_DPI = 200      # Auto: pictures kept at their own resolution up to this, finer ones brought down (user, 2026-11-29; 300 by hand for fine detail)

# The settings each stage owns (AUTO and OFF replace these; the rest of the tab is never touched)
STAGE_KEYS = {
    1: ("page_range", "dpi_mode", "assumed_page_size", "drop_duplicates", "blank_pages", "detect_covers"),
    2: ("page_treatment", "mono_force_flatten", "hybrid_strategy", "messy", "mono_dirt", "remove_pencil", "target_x_height",
        "despeckle_max_px", "near_text_max_px", "do_deskew", "deskew_lo", "deskew_hi", "auto_rotate",
        "split_spreads", "content_area_crop", "extra_padding_px", "page_size_mode", "picture_pages",
        "convert_grayscale",
        "auto_levels", "auto_levels_black_cap", "auto_levels_white_cap", "auto_levels_curve",
        "auto_levels_limit_curve"),
    3: ("text_compression", "text_chunk_pages", "jbig2_threshold_mode", "jbig2_threshold", "photo_format",
        "quality", "do_downscale", "downscale_mode", "dpi_threshold", "downscale_percent", "grey_pictures"),
    4: ("ocr_mode", "ocr_lang_auto", "ocr_lang", "lang_scope", "lang_choices"),
}

# OFF: the stage does nothing. Stage 2 OFF = the pages are taken as they are (no straightening,
# cleaning, cropping, resizing, turning or splitting); Stage 4 OFF = no OCR work (a text layer
# the input has is kept, one it hasn't stays absent).
STAGE_OFF_VALUES = {
    1: dict(page_range="", drop_duplicates="False", blank_pages="keep", detect_covers="False"),
    2: dict(page_treatment="mono", mono_force_flatten="text", target_x_height="", despeckle_max_px="0",
            do_deskew="False", auto_rotate="False", split_spreads="off", content_area_crop="False",
            extra_padding_px="0", page_size_mode="original", remove_pencil="False"),
    3: {},
    4: dict(ocr_mode="keep"),
}

PROCESS_PLAN_LABELS = {"mono": "Monochrome", "hybrid": "Text + pictures",
                       "hybrid_grey": "Text + pictures, grey pictures",
                       "hybrid_colour": "Text + pictures, colour pictures",
                       "optimize": "Lossless optimize", "ocr_only": "OCR only, pages untouched",
                       "asis": "Black and white pages as they are", "skip": "left out"}


def _stage_display(value):
    return STAGE_DISPLAY.get(str(value).strip().lower(), STAGE_DISPLAY["auto"])


def _code_of(table, shown, default):
    """The stored code of a pulldown's text; a code given instead of its text passes through."""
    if shown in table:
        return shown
    return next((code for code, text in table.items() if text == shown), default)


def stage_problem(modes, ocr_choice):
    """None, or why this combination of stages cannot run (shown before anything is queued)."""
    if modes[2] == "off" and modes[3] == "off":
        if modes[4] == "off":
            return "Nothing to do: Stages 2, 3 and 4 are all OFF."
        if modes[4] == "manual" and ocr_choice in ("keep", "none"):
            return ("With Stages 2 and 3 OFF only the OCR is done, so the text layer choice in Stage 4 has to "
                    "make a new layer: \"Always make a new layer\" or \"New layer only where old is poor\".")
        return None
    if modes[3] == "off":
        return ("Stage 2 makes new page images and Stage 3 compresses them into the PDF. Turn Stage 3 on, or "
                "turn Stage 2 off.")
    return None


def needs_book_check(modes):
    """Does a run have to look at each book first (the sample-page check)?"""
    return modes[2] == "auto" or (modes[2] == "off" and modes[3] != "off")


def stage_values(modes, cur, plan, r):
    """The settings a book runs with, as the strings the boxes hold: the boxes' own values for a
    MANUAL stage, the factory values (plus what the check found in the book) for AUTO, the
    OFF values for OFF."""
    v = dict(cur)
    v["crop_as_ticked"] = str(modes[2] == "manual")   # MANUAL: crop and padding done as ticked, never second-guessed
    D = PROCESS_DEFAULTS
    for s in (1, 2, 3, 4):
        if modes[s] == "off":
            v.update(STAGE_OFF_VALUES[s])
        elif modes[s] == "auto":
            v.update({k: D[k] for k in STAGE_KEYS[s]})
    if modes[1] == "auto":
        v.update(blank_pages="pagination", detect_covers="True", drop_duplicates="True", page_range="")
    if modes[2] == "auto":
        v.update(page_treatment="hybrid" if plan.startswith("hybrid") else "mono",
                 mono_force_flatten="auto", target_x_height="auto", do_deskew="True",
                 deskew_lo=str(AUTO_DESKEW_MIN_DEG), deskew_hi=str(AUTO_DESKEW_MAX_DEG), auto_rotate="True")
        # crop is ticked for every AUTO book; the core only crops when the pages need it
        # (crop_is_needed: text block small, a wide side margin, or drifting text)
        v.update(detect_content_area="True", content_area_crop="True", page_size_mode="uniform", extra_padding_px="0")
        # very narrow margin, exact around the content when the crop runs: 50 px unless a margin was typed in the box
        _typed = parse_float_or_none(cur.get("extra_padding_px"), default=0.0) or 0.0
        v["extra_padding_px"] = str(int(_typed)) if _typed > 0 else str(AUTO_MARGIN_PX)
        if plan.startswith("hybrid"):
            v["convert_grayscale"] = str(plan == "hybrid_grey")
            v["auto_levels"] = str(plan == "hybrid_grey")      # grey pictures are levelled too (Goodwin/Katz, 2026-11-27)
            # a colour book: its colour pictures stay as they are, each grey one is levelled on its own
            v["levels_grey_pictures"] = str(plan == "hybrid_colour")
            v["messy"] = "clean" if (r or {}).get("messy") is False else "messy"   # not checked -> messy
        if r is not None:
            v["split_spreads"] = "on" if r.get("open_face") else "off"
    if modes[3] == "auto":
        v.update(do_downscale="True", downscale_mode="dpi", dpi_threshold=str(AUTO_PICTURE_DPI))
    if modes[4] == "auto":
        v.update(ocr_mode="check", ocr_lang_auto="True", lang_scope="book", lang_choices="")
    return v


def params_from_values(v, input_path, recursive, treatment):
    """The params dict a run takes (Job), from setting strings. treatment: "mono" or "hybrid"."""
    split = split_code(v["split_spreads"])
    tc = _code_of(TC_DISPLAY, v["text_compression"], "one")
    try:
        chunk = max(1, min(psp.JBIG2_MAX_BATCH_SIZE, int(float(v["text_chunk_pages"]))))
    except ValueError:
        chunk = psp.JBIG2_BATCH_SIZE
    ocr_auto = _to_bool(v["ocr_lang_auto"])
    scope = v["lang_scope"] if v["lang_scope"] in LANG_SCOPE_DISPLAY else lang_scope_code(v["lang_scope"])
    thr_mode = v["jbig2_threshold_mode"]
    params = dict(
        input_path=input_path,
        mode=treatment,
        recursive=recursive,
        # "auto" is only ever set by the AUTO stage (never typed): grey/colour text enlarged as needed
        target_x_height="auto" if v["target_x_height"] == "auto" else parse_x_height(v["target_x_height"]),
        despeckle_max_px=parse_float_or_none(v["despeckle_max_px"], default=0.0) or 0.0,
        near_text_max_px=parse_float_or_none(v["near_text_max_px"], default=10.0) or 10.0,
        detect_content_area=_to_bool(v["detect_content_area"]),
        content_area_crop=_to_bool(v["content_area_crop"]),
        split_spreads={"on": True, "off": False}.get(split, "auto"),
        auto_rotate=_to_bool(v["auto_rotate"]),
        drop_duplicates=_to_bool(v["drop_duplicates"]),
        blank_pages=blank_pages_code(v["blank_pages"]),
        page_size_mode=v["page_size_mode"],
        extra_padding_px=parse_float_or_none(v["extra_padding_px"], default=0.0) or 0.0,
        keep_scratch_folders=_to_bool(v["keep_scratch_folders"]),
        dpi_mode=_code_of(DPI_MODE_DISPLAY, v["dpi_mode"], "metadata_first"),
        assumed_page_size=v["assumed_page_size"],
        ocr_mode=_code_of(OCR_MODE_DISPLAY, v["ocr_mode"], "check"),
        jbig2_batch_size=psp.JBIG2_MAX_BATCH_SIZE if tc == "one" else chunk,
        ocr_lang="auto" if ocr_auto else (lang_codes(v["ocr_lang"]) or ["eng"])[0],
        lang_scope=scope,
        lang_choices="+".join(lang_codes(v["lang_choices"])),
        keep_covers=_to_bool(v["detect_covers"]),
        do_deskew=_to_bool(v["do_deskew"]),
        deskew_lo=parse_float_or_none(v["deskew_lo"], default=0.0) or 0.0,
        deskew_hi=parse_float_or_none(v["deskew_hi"], default=None),
        page_range=parse_page_range(v["page_range"]),
        jbig2_threshold=("auto" if thr_mode != "Manual" else jbig2_threshold_value(v["jbig2_threshold"])),
        mono_dirt=int(max(0, min(10, round(parse_float_or_none(v["mono_dirt"], default=5.0))))),
        remove_pencil=_to_bool(v.get("remove_pencil", "False")),
        crop_as_ticked=_to_bool(v.get("crop_as_ticked", "False")),
        picture_pages=v.get("picture_pages", "edge"),
    )
    quality = int(float(v["quality"]))
    fmt = v["photo_format"]
    downscale = _to_bool(v["do_downscale"])
    params.update(
        photo_format=fmt,
        encoder_param=psp.quality_to_encoder_params(quality, fmt),
        do_downscale=downscale,
        downscale_mode=v["downscale_mode"],
        dpi_threshold=parse_float_or_none(v["dpi_threshold"], default=300.0) if downscale else None,
        downscale_percent=parse_float_or_none(v["downscale_percent"], default=50.0) if downscale else None,
        quality=quality, grey_pictures=grey_pictures_code(v.get("grey_pictures", "auto")))
    if treatment == "mono":
        params["mono_force_flatten"] = v["mono_force_flatten"]
    else:
        black = max(0.0, min(255.0, parse_float_or_none(v["auto_levels_black_cap"], default=70.0) or 0.0))
        white = max(0.0, min(255.0, parse_float_or_none(v["auto_levels_white_cap"], default=185.0) or 255.0))
        if black >= white:
            black, white = 70.0, 185.0          # the run is not refused over this (the tab warns before queueing)
        params.update(
            messy={"messy": True, "clean": False}.get(v["messy"], "auto"),
            convert_grayscale=_to_bool(v["convert_grayscale"]),
            auto_levels=_to_bool(v["auto_levels"]),
            levels_grey_pictures=_to_bool(v.get("levels_grey_pictures", "False")),
            auto_levels_black_cap=black, auto_levels_white_cap=white,
            auto_levels_curve=max(0.01, parse_float_or_none(v["auto_levels_curve"], default=1.0) or 1.0),
            auto_levels_limit_curve=_to_bool(v["auto_levels_limit_curve"]),
            hybrid_use_top_layer=False,
            hybrid_layer_mode={"text": "layer", "flatten": "flatten"}.get(v.get("mono_force_flatten"), "auto"))
    return params


def ocr_only_params(input_path, recursive, modes, cur):
    """OCR with the pages untouched (Stages 2 and 3 OFF). redo: "always" or "check"."""
    if modes[4] == "manual":
        choice = _code_of(OCR_MODE_DISPLAY, cur["ocr_mode"], "check")
        redo = "always" if choice == "create" else "check"
        auto = _to_bool(cur["ocr_lang_auto"])
        lang = "auto" if auto else (lang_codes(cur["ocr_lang"]) or ["eng"])[0]
        scope = cur["lang_scope"] if cur["lang_scope"] in LANG_SCOPE_DISPLAY else lang_scope_code(cur["lang_scope"])
        choices = "+".join(lang_codes(cur["lang_choices"])) if auto else ""
    else:
        redo, lang, scope, choices = "check", "auto", "book", ""
    label = ("redo OCR: " + ("detected, " + scope.replace("book", "per book").replace("page", "per page")
                             .replace("word", "word by word") if lang == "auto" else lang)
             + (", only poor layers" if redo == "check" else ""))
    return dict(input_path=input_path, mode="redo_ocr", mode_label=label, recursive=recursive,
                ocr_lang=lang, lang_scope=scope, lang_choices=choices, redo=redo, page_range=None,
                target_x_height=None, despeckle_max_px=0.0, keep_covers=False, do_deskew=False,
                deskew_lo=0.0, deskew_hi=0.0)


def resolve_book(modes, cur, r, input_path, recursive=False):
    """What to do with one book: (plan, params or None, note).
    modes: {1..4: "manual"/"auto"/"off"}; cur: the tab's settings as strings; r: the sample-page
    check's result (book_classifier.classify) or None when no check was made."""
    note = ""
    if r is not None:
        note = "; ".join(r.get("flags") or []) or (r.get("reasons") or [""])[0]
        kind = r.get("kind")
        if kind in ("vector", "already_optimal"):
            plan = "optimize"
        elif r.get("ocr_only"):
            plan = "ocr_only"
        elif modes[2] == "auto":
            plan = ("hybrid_grey" if r.get("grayscale") else "hybrid_colour") if kind == "hybrid" else "mono"
        elif r.get("bilevel"):
            plan = "asis"
        else:
            return "skip", None, ("the pages are not black and white, and Stage 2 (graphical processing) is OFF, "
                                  "so they cannot be compressed as they are")
        if plan.startswith("hybrid") and r.get("messy") is not None:
            note = ("messy scan; " if r.get("messy") else "clean scan; ") + note
    else:
        plan = cur["page_treatment"] if cur["page_treatment"] in TREATMENT_DISPLAY else "hybrid"
    if plan == "ocr_only":
        choice = _code_of(OCR_MODE_DISPLAY, cur["ocr_mode"], "check")
        if modes[4] == "off" or (modes[4] == "manual" and choice in ("keep", "none")):
            return "skip", None, "the pages are already in this app's layout and OCR is not wanted: nothing to do"
        return "ocr_only", ocr_only_params(input_path, recursive, modes, cur), note
    v = stage_values(modes, cur, plan, r)
    treatment = "hybrid" if plan.startswith("hybrid") else "mono"
    params = params_from_values(v, input_path, recursive, treatment)
    if plan == "optimize":
        params["mode"] = "optimize"
    if modes[2] == "auto":
        # AUTO never despeckles near letters by more than 2 px (only a size the user enters by hand goes higher)
        params["near_text_max_px"] = min(float(params.get("near_text_max_px") or 2.0), 2.0)
        label = "auto: " + PROCESS_PLAN_LABELS[plan].lower()
        if plan.startswith("hybrid"):
            label += ", messy scan" if v["messy"] != "clean" else ", clean scan"
    elif modes[2] == "off":
        label = "pages as they are"
    else:
        label = PROCESS_PLAN_LABELS[treatment].lower()
    params["mode_label"] = label
    return plan, params, note


def djvu_sample_folder(path, cancel=None, count=24):
    """A DjVu book can't be looked at directly: sample pages drawn with ddjvu, as a folder of
    images the book check can read. The caller removes the folder."""
    import tempfile
    from PIL import Image
    psp.require_djvulibre()       # finds DjVuLibre and puts it on the path
    n = psp.djvu_page_count(path)
    k = min(count, n)
    pages = sorted({1 + int(i * (n - 1) / max(1, k - 1)) for i in range(k)})
    folder = tempfile.mkdtemp(prefix="djvu_sample_")
    try:
        for pg in pages:
            if cancel is not None and cancel.is_set():
                break
            ppm = os.path.join(folder, f"p{pg:05d}.ppm")
            rc, _out, err = psp._run(["ddjvu", "-format=ppm", f"-page={pg}", psp._djvulibre_path(path), ppm])
            if rc != 0:
                raise RuntimeError(f"ddjvu failed on page {pg}: {err.strip()}")
            dpi = psp.djvu_page_info(path, pg)[2]        # the resolution travels with the sample page
            with Image.open(ppm) as im:
                im.save(os.path.join(folder, f"p{pg:05d}.png"), dpi=(dpi, dpi))
            os.remove(ppm)
    except BaseException:
        shutil.rmtree(folder, ignore_errors=True)
        raise
    return folder


class ProcessTab(ttk.Frame):
    """The one tab that converts: four stages (Preprocessing, Graphical processing, Compression,
    OCR), each MANUAL (its options), AUTO (the app decides, for each book) or OFF (skipped).
    Stage 2 holds the page type: monochrome, or text + pictures. Self-contained:
    builds every option itself; the settings live under [process] in config.ini."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self.vars = {}  # config-key -> tk.Variable, for save/load and autosave
        self.values = load_config_section("process", PROCESS_DEFAULTS)
        self._checking = None    # (queue row, threading.Event) of the book being looked at
        self._build()
        self._install_autosave()

    def _v(self, key, ctor):
        """Create (and register) a tk variable for `key`, seeded from
        self.values (config.ini, falling back to the hardcoded default)."""
        var = ctor(value=self.values[key])
        self.vars[key] = var
        return var

    SECTION_BASE = {1: 1000, 2: 2000, 3: 3000}
    SECTION_TITLES = {1: "Preprocessing", 2: "Content area and margins", 3: "Post-processing"}

    def _row(self, stage, only=None, rank=None, section=None, order=None):
        """A new option row in a stage's box. only: "mono" or "hybrid" for a row that applies to
        one page treatment only (greyed out under the other). rank orders it within the box
        (default: build order). section (1, 2, 3; Stage 2 only): the sub-section the row sits
        in (see _section_header); order puts it at a fixed place inside that sub-section
        (default: build order)."""
        group = self.stage_boxes[stage]
        self._row_seq += 1
        row = ttk.Frame(group)
        if section is not None and rank is None:
            rank = self.SECTION_BASE[section] + (order if order is not None else 10 + self._row_seq)
        row.flow_order = (0, self._row_seq if rank is None else rank)
        row.only = only
        self._rows_by_stage[stage].append(row)
        return row

    def _section_header(self, stage, section):
        """A heading line that starts a sub-section of a stage's box (a full line of its own)."""
        row = ttk.Frame(self.stage_boxes[stage])
        row.flow_order = (0, self.SECTION_BASE[section] - 1)
        row.only = None
        ttk.Label(row, text=self.SECTION_TITLES[section], font=("Segoe UI", 10, "bold")).pack(side="left")
        ttk.Separator(row, orient="horizontal").pack(side="left", fill="x", expand=True, padx=(8, 0))
        self._rows_by_stage[stage].append(row)
        row.pack(fill="x", **FIELD_PAD)
        return row

    # -- construction ------------------------------------------------
    def _build(self):
        pad = FIELD_PAD

        # Scrollable container -- tab content can keep growing (more
        # options added over time) without needing the whole app window
        # to grow to match. Verified directly this was a real bug, not
        # hypothetical: adding the strategy-toggle group box to the
        # Hybrid tab made that tab's natural content height exceed the
        # fixed window size, and since the log panel is packed AFTER the
        # notebook without expand=True, Tkinter's pack manager starved
        # it down to zero visible height rather than shrinking the
        # notebook -- the log looked like it had vanished, when really
        # the window just couldn't fit both anymore.
        canvas = tk.Canvas(self, highlightthickness=0)
        vscroll = ttk.Scrollbar(self, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=vscroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        vscroll.pack(side="right", fill="y")

        outer = ttk.Frame(canvas)
        self.scroll_canvas, self.content = canvas, outer  # App._fit_default_geometry measures these
        outer_window = canvas.create_window((0, 0), window=outer, anchor="nw")
        outer.bind("<Configure>", lambda _e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.bind("<Configure>", lambda e: canvas.itemconfig(outer_window, width=e.width))

        def _wheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")

        def _wheel_up(_event):
            canvas.yview_scroll(-1, "units")

        def _wheel_down(_event):
            canvas.yview_scroll(1, "units")

        def _bind_wheel(_e):
            canvas.bind_all("<MouseWheel>", _wheel)
            canvas.bind_all("<Button-4>", _wheel_up)
            canvas.bind_all("<Button-5>", _wheel_down)

        def _unbind_wheel(_e):
            canvas.unbind_all("<MouseWheel>")
            canvas.unbind_all("<Button-4>")
            canvas.unbind_all("<Button-5>")

        # Only scroll THIS canvas while the mouse is over it -- a global
        # bind_all held permanently would hijack scrolling everywhere
        # else in the app too, including inside the log panel.
        canvas.bind("<Enter>", _bind_wheel)
        canvas.bind("<Leave>", _unbind_wheel)

        # --- Input selection ---
        grp_in = FlowGroup(outer, text="Input")
        grp_in.pack(fill="x", **pad)
        # Below the input, the four stages, each with its pulldown; the rows are built below
        # and land in their stage's box.
        self._row_seq = 0
        self._build_stage_boxes(outer)

        self.input_var = self._v("input_path", tk.StringVar)
        row_in = ttk.Frame(grp_in)
        row_in.pack(fill="x", **pad)
        ttk.Label(row_in, text="Path (file or folder):").pack(side="left")
        ttk.Entry(row_in, textvariable=self.input_var, width=20).pack(
            side="left", padx=(4, 4), fill="x", expand=True)
        ttk.Button(row_in, text="Browse Folder...", command=self._browse_folder).pack(side="left", padx=2)
        ttk.Button(row_in, text="Browse File...", command=self._browse_file).pack(side="left", padx=2)

        row_rec = ttk.Frame(grp_in)
        row_rec.pack(fill="x", **pad)
        self.recursive_var = self._v("recursive", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_rec, text="Recurse into subfolders",
                         variable=self.recursive_var).pack(side="left")
        help_icon(row_rec, "Also looks inside subfolders of the folder you picked, instead of just "
                            "the top level. Each subfolder full of image files is treated as its own "
                            "book; each subfolder full of PDF or DjVu files is processed as its own "
                            "batch. Turn this on if your books are organized in folders-within-folders.")

        row_pages = self._row(1)
        row_pages.pack(fill="x", **pad)
        self.page_range = LabeledEntry(
            row_pages, "Page/image range (e.g. 1-10):", default=self.values["page_range"], width=10,
            tooltip="Only process some of the pages instead of the whole book -- handy for trying "
                    "out your settings on a few pages before committing to a long run. Example: "
                    "\"1-10\" processes just the first 10 pages. This applies separately to EACH "
                    "book: if you point this at a folder containing many books, every single one "
                    "gets its own pages 1-10, not just the first book found. Leave this box blank "
                    "to process every page of every book.")
        self.page_range.pack(side="left")
        self.vars["page_range"] = self.page_range.var

        # --- Page type (Stage 2): monochrome, or text + pictures ---
        for sec in (1, 2, 3):
            self._section_header(2, sec)
        row_treat = self._row(2, section=1, order=1)
        row_treat.pack(fill="x", **pad)
        ttk.Label(row_treat, text="Page type:").pack(side="left")
        saved = self.values["page_treatment"]
        self.treatment_var = tk.StringVar(value=saved if saved in TREATMENT_DISPLAY else "hybrid")
        self.vars["page_treatment"] = self.treatment_var
        ttk.Radiobutton(row_treat, text="Monochrome", variable=self.treatment_var,
                        value="mono", command=self._apply_states).pack(side="left", padx=(6, 0))
        ttk.Radiobutton(row_treat, text="Text + pictures", variable=self.treatment_var,
                        value="hybrid", command=self._apply_states).pack(side="left", padx=(6, 0))
        help_icon(row_treat, "\"Monochrome\": the whole page becomes one layer with only two colours, black "
                              "and white (JBIG2), pictures included -- they are thresholded with the page. "
                              "For books of text. (\"Monochrome\" here means exactly two colours, black and "
                              "white, with no greys. In everyday English \"black and white\" often means "
                              "greyscale; that is not what this is.)\n\n"
                              "\"Text + pictures\": the text is black and white (JBIG2); the picture areas "
                              "are found and kept as pictures (JPEG or JPEG 2000, grey or colour), "
                              "compressed in Stage 3. For books with photographs, plates or drawings in "
                              "grey or colour.")

        # --- Scan resolution (image files) ---

        row_dpi = self._row(1)
        row_dpi.pack(fill="x", **pad)
        ttk.Label(row_dpi, text="DPI estimation:").pack(side="left")
        self.dpi_mode_var = self._v("dpi_mode", tk.StringVar)
        # Combobox displays/stores whatever string is put in it, but the
        # underlying dpi_mode value process_scanned_pdf.py expects is a
        # short code ("metadata_first"/"force_estimate") -- map between
        # them explicitly (both directions) rather than assuming
        # self.dpi_mode_var holds the code, since binding textvariable
        # directly to the combobox means IT actually holds whatever
        # display string was last selected, not the code. Lenient on
        # load: accepts either a short code (fresh install, from
        # COMMON_DEFAULTS) or a previously-saved display string (any
        # subsequent run), so a config.ini written by this same scheme
        # round-trips correctly either way.
        _DPI_MODE_DISPLAY = DPI_MODE_DISPLAY
        self._dpi_mode_display_to_code = {v: k for k, v in _DPI_MODE_DISPLAY.items()}
        dpi_mode_box = ttk.Combobox(row_dpi, textvariable=self.dpi_mode_var, state="readonly", width=46,
                                     values=list(_DPI_MODE_DISPLAY.values()))
        initial_raw = self.values["dpi_mode"]
        initial_display = (_DPI_MODE_DISPLAY.get(initial_raw) or
                            (initial_raw if initial_raw in self._dpi_mode_display_to_code
                             else _DPI_MODE_DISPLAY["metadata_first"]))
        dpi_mode_box.set(initial_display)
        dpi_mode_box.pack(side="left", padx=(6, 0))

        row_pagesize = self._row(1)
        row_pagesize.pack(fill="x", **pad)
        ttk.Label(row_pagesize, text="  ...assuming this page size (Euro standard):").pack(side="left")
        self.assumed_page_size_var = self._v("assumed_page_size", tk.StringVar)
        pagesize_box = ttk.Combobox(row_pagesize, textvariable=self.assumed_page_size_var, state="readonly",
                                     width=6, values=["A3", "A4", "A5", "B3", "B4", "B5"])
        pagesize_box.pack(side="left", padx=(6, 0))
        help_icon(row_pagesize, "Only matters for plain image files (like JPEG or TIFF scans), and "
                                 "only when their scan resolution (DPI) can't be read automatically. "
                                 "The program works out the resolution by assuming the original paper "
                                 "was this size and comparing it to the image's pixel dimensions -- so "
                                 "pick whichever size your originals actually were. This has no effect "
                                 "on PDF or DjVu files, since those already carry their own reliable "
                                 "page-size information built in.")

        # --- Text options ---

        row_flat = self._row(2, section=1, order=3)
        row_flat.pack(fill="x", **pad)
        ttk.Label(row_flat, text="Content-type detection:").pack(side="left")
        # stored: auto / text / flatten (the codes the settings file and the core use); shown: readable names
        saved = self.values["mono_force_flatten"]
        self.mono_flatten_var = tk.StringVar(value=saved if saved in ("text", "flatten", "auto") else "auto")
        self.vars["mono_force_flatten"] = self.mono_flatten_var
        ctd_names = {"auto": "Auto", "flatten": "Flatten", "text": "Use layer data"}
        ctd_codes = {v: k for k, v in ctd_names.items()}
        self._ctd_display_var = tk.StringVar(value=ctd_names[self.mono_flatten_var.get()])
        self.mono_flatten_combo = ttk.Combobox(row_flat, textvariable=self._ctd_display_var, state="readonly",
                                               width=14, values=list(ctd_names.values()))
        self.mono_flatten_combo.pack(side="left", padx=(6, 0))
        self.mono_flatten_combo.bind("<<ComboboxSelected>>", lambda _e: self.mono_flatten_var.set(
            ctd_codes.get(self._ctd_display_var.get(), "auto")))
        self.mono_flatten_var.trace_add("write", lambda *_: self._ctd_display_var.set(
            ctd_names.get(self.mono_flatten_var.get(), "Auto")))
        help_icon(row_flat,
                  "How the app tells text areas from picture areas on each page. It matters for PDF and DjVu "
                  "files, whose pages are built from layers (a black-and-white text layer, with picture or "
                  "background layers behind it). JPG and TIF scans have no layers and are always flattened.\n\n"
                  "Flatten: every file is treated like a JPG/TIF scan. All the layers are combined into one "
                  "image, and the text areas and the picture areas are found in that image.\n\n"
                  "Use layer data: the file's own layers are used. The black pixels of the top black-and-white "
                  "layer are the text. Every other layer is treated either (a) as a picture, where it forms a "
                  "contiguous block of sufficiently dark pixels, or (b) as \"dirty paper\" and made white. "
                  "The Page dirt slider sets that darkness threshold. With the Monochrome page type, (a) cannot "
                  "happen -- pictures are not kept as pictures -- so everything outside the text layer is (b). "
                  "A page that has no separate text layer (one flat image, as in a PDF made from scans) is "
                  "flattened, as there is nothing to use.\n\n"
                  "Auto (recommended): decides page by page whether the layer data can be used or the page "
                  "should be flattened. The layers are used when the page has a real, sparse text layer with "
                  "nothing missing from it; a page whose \"text layer\" is mostly black, or whose letters are "
                  "partly in the layer behind it, is flattened.")

        row_xh = self._row(2, section=1, order=4)
        row_xh.pack(fill="x", **pad)
        shown_xh = self.values["target_x_height"]
        if parse_x_height(shown_xh) is None:
            shown_xh = ""                  # older settings: "auto" / "keep" -> empty (keep)
        self.x_height = LabeledEntry(
            row_xh, "Target x-height (px):",
            default=shown_xh, width=8)
        self.x_height.pack(side="left")
        self.vars["target_x_height"] = self.x_height.var
        ttk.Label(row_xh, text="(empty: keep)").pack(side="left", padx=(4, 0))
        help_icon(row_xh, "How tall the text comes out, in pixels (\"x-height\" = height of a small "
                           "letter like \"x\").\n\n"
                           "Empty (the default): keep. Nothing is resized -- the pages keep their own "
                           "resolution, and with \"text layer\" page conversion a PDF's text layer is "
                           "taken as it is.\n\n"
                           "A number: the text is resized to about that height. Greyscale and colour "
                           "scans are resized smoothly before anything else (like ScanTailor: e.g. 40 "
                           "gives smooth letters on a low-resolution scan); black-and-white pages are "
                           "rescaled at the end. Text already within 1.5x of the number is left at its "
                           "own size.\n\n"
                           "With this stage on AUTO the box is not used: greyscale and colour scans with "
                           "letters under 32 px tall are enlarged to 40 px before they are made black and "
                           "white, letters over 70 px are reduced to 60, and black-and-white scans are "
                           "never resized. The page's size on screen stays the same.")

        # --- Page dirt (Mono and Hybrid tabs; user, 2026-11-14) --- how dark a
        # stain may be and still be evened out to white before the text is cut
        # to black and white (psp.even_paper_tone). The Auto tab keeps the default.
        # Where it sits (user, 2026-11-14): on the Hybrid tab beside "Messy" (greyed out
        # when "Clean" is chosen: a clean book's text is already pure black and white,
        # which the evening leaves alone); on the Mono tab in a row of its own, always
        # live, since only the run finds out whether a page is grey/colour or already
        # black and white.
        def build_dirt(row_dirt, lead=0, note=None):
            self._dirt_label = ttk.Label(row_dirt, text="Page dirt:")
            self._dirt_label.pack(side="left", padx=(lead, 0))
            try:
                saved_dirt = int(max(0, min(10, round(float(self.values.get("mono_dirt", 5))))))
            except (TypeError, ValueError):
                saved_dirt = 5
            self.mono_dirt_var = tk.IntVar(value=saved_dirt)
            self.vars["mono_dirt"] = self.mono_dirt_var
            self._dirt_scale = tk.Scale(row_dirt, from_=0, to=10, resolution=1, orient="horizontal", length=170,
                                        variable=self.mono_dirt_var, showvalue=True)
            self._dirt_scale.pack(side="left", padx=(6, 0))
            self._dirt_scale_fg = self._dirt_scale.cget("fg")
            self._dirt_button = ttk.Button(row_dirt, text="Preview a page...",
                                           command=lambda: show_dirt_preview(self))
            self._dirt_button.pack(side="left", padx=(8, 0))
            if note:
                ttk.Label(row_dirt, text=note, foreground="#666666").pack(side="left", padx=(8, 0))
            help_icon(row_dirt,
                      "For grey and colour scans of stained pages: brown stains, foxing, damp marks and "
                      "shading from the binding.\n\n"
                      "Before a page is turned black and white its paper is evened out, so a stain comes "
                      "out white instead of as a black blotch over the words. This number says how dark "
                      "a stain may be and still be treated as paper.\n\n"
                      "0: off -- the whole page is cut at one fixed darkness.\n"
                      "5 (the default): stains up to about half as dark as the paper are removed.\n"
                      "10: almost anything wide and dark is treated as a stain.\n\n"
                      "Too high, and wide areas of real black (a solid ornament, a seal, a dark "
                      "engraving) start to break up or turn white. Too low, and dark stains stay as "
                      "blotches. Print itself is not affected either way."
                      + " Pictures kept as pictures (text + pictures) are not touched: only the "
                      "black-and-white text layer is.\n\n"
                      "It does not help with a dark spot no bigger than a letter or two: that looks "
                      "like print at any setting.\n\n"
                      "\"Preview a page...\" shows one page of the input at any setting. Pages that are "
                      "already pure black and white are not touched."
                      + "\n\nGreyed out for text + pictures while \"Clean\" is chosen under \"Source "
                      "detection\": a clean book's text is already pure black and white, so there is nothing "
                      "to even out.")
        self._build_dirt = build_dirt
        row_dirt = self._row(2, section=1, order=5)
        row_dirt.pack(fill="x", **pad)
        build_dirt(row_dirt, note="(grey and colour scans only)")

        # --- Remove pencil marks (optional; off by default) --- pencil_clean.py
        row_pencil = self._row(2, section=3)
        row_pencil.pack(fill="x", **pad)
        self.remove_pencil_var = self._v("remove_pencil", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_pencil, text="Remove marks in the margins",
                        variable=self.remove_pencil_var).pack(side="left")
        help_icon(row_pencil,
                  "For books with pencil or pen marks, stains and blots in the margins around the text.\n\n"
                  "Only marks that lie completely outside the text area are removed. The text area is the box the "
                  "page's letters make. Anything inside it, and anything that touches it, is never removed, "
                  "whatever it is: an underline, a bracket joined to a letter, a mark between lines all stay. "
                  "(Specks are handled by the despeckle setting, with the sizes entered there.)\n\n"
                  "Pages that are not ordinary text (pictures, maps, short pages) are left as they are. A page "
                  "where more than a third of the ink would go is left as it was.\n\n"
                  "Off by default.")

        # --- Speck removal --- (the Auto tab takes it, from the tab matching the book)

        row_ds = self._row(2, section=3)
        row_ds.pack(fill="x", **pad)
        self.despeckle = LabeledEntry(
            row_ds, "Despeckle (px):",
            default=self.values["despeckle_max_px"], width=8)
        self.despeckle.pack(side="left")
        self.vars["despeckle_max_px"] = self.despeckle.var
        help_icon(row_ds, "Removes small, stray dark specks left over from scanning -- dust, dirt, "
                           "or sensor noise -- that measure no bigger than this many pixels across. "
                           "Set to 0 to turn this off. This is applied carefully so it doesn't erase "
                           "real punctuation: a period, colon, or accent mark is kept as long as "
                           "it's sitting close to other text and is bigger than the smaller size set "
                           "in the option just below.")

        row_dsnt = self._row(2, section=3)
        row_dsnt.pack(fill="x", **pad)
        self.near_text_max = LabeledEntry(
            row_dsnt, "  ...even near text (px):",
            default=self.values["near_text_max_px"], width=8)
        self.near_text_max.pack(side="left")
        self.vars["near_text_max_px"] = self.near_text_max.var
        help_icon(row_dsnt, "A second, usually smaller size limit that applies even to specks "
                             "sitting right next to a letter. A speck of dust can easily land "
                             "directly beside a word, and being close to text doesn't make it real "
                             "punctuation -- genuine periods and accent marks are rarely smaller "
                             "than this, so anything under this size is removed even when it's next "
                             "to text.")

        # --- Text compression (JBIG2) --- both settings that decide how small
        # the black-and-white text gets, in one box (user, 2026-10-14)
        row_tc = self._row(3)
        row_tc.pack(fill="x", **pad)
        ttk.Label(row_tc, text="Text compression:").pack(side="left")
        _TC_DISPLAY = TC_DISPLAY
        self._tc_display_to_code = {v: k for k, v in _TC_DISPLAY.items()}
        self.text_compression_var = tk.StringVar()
        self.vars["text_compression"] = self.text_compression_var
        tc_box = ttk.Combobox(row_tc, textvariable=self.text_compression_var, state="readonly", width=24,
                              values=list(_TC_DISPLAY.values()))
        raw = {"max": "one", "standard": "chunks"}.get(self.values.get("text_compression", "one"),
                                                        self.values.get("text_compression", "one"))
        tc_box.set(_TC_DISPLAY.get(raw) or (raw if raw in self._tc_display_to_code else _TC_DISPLAY["one"]))
        tc_box.pack(side="left", padx=(6, 0))
        tc_box.bind("<<ComboboxSelected>>", lambda _e: self._toggle_text_compression())
        self.text_chunk_pages = LabeledEntry(row_tc, "", default=self.values.get("text_chunk_pages", "60"), width=5)
        self.text_chunk_pages.pack(side="left", padx=(4, 0))
        self.vars["text_chunk_pages"] = self.text_chunk_pages.var
        self.text_chunk_label = ttk.Label(row_tc, text="pages")
        self.text_chunk_label.pack(side="left", padx=(4, 0))
        self.tc_analyze_button = ttk.Button(row_tc, text="Analyze & recommend...", command=self._on_analyze_text)
        self.tc_analyze_button.pack(side="left", padx=(10, 0))
        help_icon(row_tc,
                  "How the black-and-white text is compressed. The encoder stores each letter shape once "
                  "in a \"dictionary\" and reuses it on every page; the more pages share one dictionary, "
                  "the smaller the file -- but the slower the encoding, and by how much varies a lot "
                  "from book to book.\n\n"
                  "One dictionary per book: smallest text (books over 700 pages get a few, of equal "
                  "size). Chunks of N pages: a new dictionary every N pages -- faster, bigger.\n\n"
                  "Measured on real books (60-page chunks -> one dictionary):\n"
                  "  clean flatbed book, 681 p.: 15.6 -> 11.0 MB (-30%), 1 -> 4 min\n"
                  "  clean book, 206 p.: 4.1 -> 3.0 MB (-26%), 14 -> 19 s\n"
                  "  small pages, 133 p.: 2.1 -> 2.0 MB (-5%), 9 -> 18 s\n"
                  "  photographed book: almost no saving, but hours instead of minutes -- there, "
                  "SMALLER chunks (20-30) are much faster at the same size."
                  + "\n\n\"Analyze & recommend\" tests about 30 pages of this book (1-4 minutes) and "
                  "shows the projected size and time for each setting.")
        self._toggle_text_compression()

        row_thr = self._row(3)
        row_thr.pack(fill="x", **pad)
        ttk.Label(row_thr, text="Letter matching:").pack(side="left")
        mode = self.values.get("jbig2_threshold_mode", JBIG2_THRESHOLD_MODES[0])
        self.jbig2_threshold_mode_var = tk.StringVar(value=mode if mode in JBIG2_THRESHOLD_MODES
                                                      else JBIG2_THRESHOLD_MODES[0])
        self.vars["jbig2_threshold_mode"] = self.jbig2_threshold_mode_var
        mode_box = ttk.Combobox(row_thr, textvariable=self.jbig2_threshold_mode_var, state="readonly",
                                width=20, values=JBIG2_THRESHOLD_MODES)
        mode_box.pack(side="left", padx=(6, 0))
        self.jbig2_threshold_var = tk.StringVar(
            value=f"{jbig2_threshold_value(self.values.get('jbig2_threshold', '0.85')):.2f}")
        self.vars["jbig2_threshold"] = self.jbig2_threshold_var
        self.jbig2_threshold_entry = ttk.Entry(row_thr, textvariable=self.jbig2_threshold_var, width=6)
        self.jbig2_threshold_entry.pack(side="left", padx=(6, 0))
        def _toggle_thr(_e=None):
            manual = self.jbig2_threshold_mode_var.get() == "Manual"
            self.jbig2_threshold_entry.configure(state="normal" if manual else "disabled")
        mode_box.bind("<<ComboboxSelected>>", _toggle_thr)
        _toggle_thr()
        self._toggle_thr = _toggle_thr
        help_icon(row_thr,
                  'How alike two letter shapes must be for the encoder to store them once and reuse that one shape (the "dictionary" above). 1.00 would mean identical pixels; lower merges shapes that differ more: smaller text, but at some point two DIFFERENT characters look alike enough to merge, and one is printed for the other (an e for a c, a 6 for an 8) with no visible sign. This is the known risk of "lossy" JBIG2; Adobe Acrobat\'s Optimize PDF takes it too.\n\n'
                  'WHY LETTER SIZE DECIDES: the more pixels a letter has, the more two different letters differ in pixels, so big letters can be matched loosely without mix-ups; small letters (300 dpi, small print) need exact matching.\n\n'
                  'AUTO measures the typical letter height on the pages being encoded and picks:\n'
                  '  38 px or taller (about 600 dpi, normal print): 0.85\n'
                  '  26-37 px: 0.88\n'
                  "  under 26 px (300 dpi, small print): 0.92 -- exact, this app's long-standing setting\n"
                  'The log says what it measured and chose.\n\n'
                  'MANUAL: type a value between 0.50 and 1.00 (0.85 suggested for 600 dpi text).\n\n'
                  'TESTED (2026-10-14) on Place, Tarot Mysticism, 600 dpi, letters about 44 px tall -- 40 pages, 70,385 letters, each compared pixel by pixel before and after:\n'
                  '  0.92: text 100%   0.88: 46%   0.85: 34%   0.82: 29%   0.80: 28%   0.75: 26%\n'
                  '  not one letter turned into another, even at 0.75 -- the most-changed letters were the same letter with slightly different edges; the few OCR differences were reading noise (rn read as m).\n'
                  '  Wistrich, Jews of Vienna (600 dpi Acrobat scan, 40 pages), text vs the original file: 0.92: 54%   0.85: 17%   0.80: 12%   (Acrobat Optimize PDF: 26%).\n\n'
                  'Below 0.85 the gain is small (34% -> 26% above), so lower values are rarely worth it. The 26-37 px and under-26 px bands are cautious, not yet measured.')

        # --- Page options --- (content-area detection/crop, padding, page
        # size, and deskew all act on the page as a whole, not on text
        # specifically -- split out from Text options above per direct
        # request, since they'd been living there just because they were
        # added around the same time, not because they belong there.)
        # Three boxes (user, 2026-10-25): page size and cropping and the
        # duplicate/empty pages are on the Auto tab's panel too; Auto decides
        # the page fixes itself.

        # Cleaning outside each page's content box (psp.apply_book_content_areas, edge bars,
        # scanner borders, surround crops) happens ONLY when "Crop pages to content" is ticked
        # (user, 2026-11-10; before that it ran on every page and erased margin page numbers).
        # "Auto-detect content area" is not a choice; its config value is kept only so old
        # config.ini files still load.
        self.content_area_var = self._v("detect_content_area", lambda value: tk.BooleanVar(value=True))

        row_ca2 = self._row(2, section=2)
        row_ca2.pack(fill="x", **pad)
        self.content_area_crop_var = self._v("content_area_crop",
                                              lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_ca2, text="Crop pages to content",
                         variable=self.content_area_crop_var).pack(side="left")
        help_icon(row_ca2, "Ticked: each page is found its content box (text, headers, page numbers, "
                            "pictures); everything outside it -- specks, shadows, scanner edges and "
                            "bars -- is erased, and the pages are trimmed down to the content with "
                            "one shared size for the whole book, so the output pages get smaller, "
                            "with less empty margin. Each page's text column is centred; "
                            "a page with less on it (a poem or quotation set flush left or right, a "
                            "chapter's short last page) keeps its place in the column, taken from the "
                            "neighbouring full pages.\n\n"
                            "Unticked: nothing is cropped and nothing is cleaned -- every page keeps "
                            "its own size and every mark on it. The only changes left are the specks "
                            "\"Despeckle\" takes out (if you set it), a scan's off-white or grey "
                            "paper going white, and the JBIG2 letter matching. A page that is already "
                            "pure black and white comes out the same as it went in.")

        row_padpx = self._row(2, section=2)
        row_padpx.pack(fill="x", **pad)
        self.extra_padding_px = LabeledEntry(
            row_padpx, "Padding (px):",
            default=self.values["extra_padding_px"], width=8)
        self.extra_padding_px.pack(side="left")
        self.vars["extra_padding_px"] = self.extra_padding_px.var
        help_icon(row_padpx, "Adds a plain white border of exactly this many pixels around every "
                              "page, on all four sides (0 = none). This is a fixed amount you're "
                              "choosing yourself, on top of whichever \"Page size\" option is picked "
                              "below -- it doesn't try to match other pages' sizes, it just adds "
                              "this exact border to each page as-is.")

        row_pics = self._row(2, section=2)
        row_pics.pack(fill="x", **pad)
        ttk.Label(row_pics, text="Full-page pictures:").pack(side="left")
        self.picture_pages_var = self._v("picture_pages", tk.StringVar)
        pic_names = {"edge": "No margin on the side they fill", "pad": "Same padding as other pages"}
        pic_codes = {v: k for k, v in pic_names.items()}
        self._picture_pages_display_var = tk.StringVar(
            value=pic_names.get(self.picture_pages_var.get(), pic_names["edge"]))
        pic_box = ttk.Combobox(row_pics, textvariable=self._picture_pages_display_var, state="readonly",
                               width=32, values=list(pic_names.values()))
        pic_box.pack(side="left", padx=(6, 0))
        pic_box.bind("<<ComboboxSelected>>", lambda _e: self.picture_pages_var.set(
            pic_codes.get(self._picture_pages_display_var.get(), "edge")))
        self.picture_pages_var.trace_add("write", lambda *_: self._picture_pages_display_var.set(
            pic_names.get(self.picture_pages_var.get(), pic_names["edge"])))
        help_icon(row_pics, "For a page whose picture is wider or taller than the book's text (a plate or "
                            "photo that runs to the edge of the paper).\n\n"
                            "\"No margin on the side they fill\": no padding is added there, so the picture "
                            "reaches the page edge.\n\n"
                            "\"Same padding as other pages\": the page keeps its margins like any other.\n\n"
                            "Either way, a page that still comes out bigger than the rest is shown smaller "
                            "(its resolution setting only; no pixel changes).")

        row_pgsize = self._row(2, section=2)
        row_pgsize.pack(fill="x", **pad)
        ttk.Label(row_pgsize, text="Page size:").pack(side="left")
        self.page_size_mode_var = self._v("page_size_mode", tk.StringVar)
        # The stored value is the code ("original"/"uniform"/"forced"); the box shows the readable names.
        size_names = {"original": "Original size", "uniform": "Same size, except outliers",
                      "forced": "Force all pages the same size"}
        size_codes = {v: k for k, v in size_names.items()}
        self._page_size_display_var = tk.StringVar(
            value=size_names.get(self.page_size_mode_var.get(), size_names["uniform"]))
        size_box = ttk.Combobox(row_pgsize, textvariable=self._page_size_display_var, state="readonly",
                                width=28, values=list(size_names.values()))
        size_box.pack(side="left", padx=(6, 0))
        size_box.bind("<<ComboboxSelected>>", lambda _e: self.page_size_mode_var.set(
            size_codes.get(self._page_size_display_var.get(), "uniform")))
        self.page_size_mode_var.trace_add("write", lambda *_: self._page_size_display_var.set(
            size_names.get(self.page_size_mode_var.get(), size_names["uniform"])))
        help_icon(row_pgsize, "\"Original size\": every page keeps its own size (after cropping, "
                               "if that's turned on above) -- pages are never padded to match each "
                               "other, so if some scans came out a little bigger or smaller than "
                               "others, that difference stays visible in the output.\n\n"
                               "\"Same size, except outliers\": the book's ordinary pages all get one "
                               "size. A page a little larger than the rest (a footnote runs down, the "
                               "scan was cut larger) gives up some of its white margin to match, and "
                               "the text is never cut. A page whose text is far too big or too wide "
                               "for the book's page (a fold-out table, say) keeps its own size. "
                               "Recommended for most books.\n\n"
                               "\"Force all pages the same size\": every page is padded with white "
                               "space to the size of the largest page, whatever it is. One page with "
                               "a very large text area makes the margins of all the others wide.")

        row_split = self._row(2, section=2)
        row_split.pack(fill="x", **pad)
        ttk.Label(row_split, text="Open-face scans (two pages per image):").pack(side="left")
        self.split_spreads_var = tk.StringVar(value=SPLIT_DISPLAY[split_code(self.values["split_spreads"])])
        self.vars["split_spreads"] = self.split_spreads_var
        ttk.Combobox(row_split, textvariable=self.split_spreads_var, state="readonly", width=22,
                     values=list(SPLIT_DISPLAY.values())).pack(side="left", padx=(6, 0))
        help_icon(row_split, "For scans where each image shows two book pages side by side: "
                              "each such image is cut at the spine and becomes two pages.\n\n"
                              "Detect per book (recommended): each book is looked at first "
                              "(a minute or two a book) -- split when most of its "
                              "pages are two-page spreads. The log says what was found.\n\n"
                              "The spine is found from the shadow in the fold or the empty strip "
                              "between the pages, not from printed lines, so tables and rules don't "
                              "confuse it. Images taller than wide (covers, single pages) are left whole.\n\n"
                              "Works for image folders and PDFs (not DjVu). For a PDF, the old text "
                              "layer can't follow the cut: choose \"create\" OCR to get new text.")

        row_rot = self._row(2, section=2)
        row_rot.pack(fill="x", **pad)
        self.auto_rotate_var = self._v("auto_rotate", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_rot, text="Fix rotated pages", variable=self.auto_rotate_var).pack(side="left")
        help_icon(row_rot, "Turns pages that were scanned sideways or upside down, judged from the "
                           "direction of the text on every page.\n\n"
                           "Pages PRINTED sideways (a wide table or graph you turn the book to read) "
                           "stay sideways, as in the printed book: a page is only turned when the "
                           "page itself lies wrong on the scan, not just its content.\n\n"
                           "Works together with \"Open-face scans\": a spread scanned on its side is "
                           "turned first, then split.")

        row_dsk = self._row(2, section=2)
        row_dsk.pack(fill="x", **pad)
        self.deskew_var = self._v("do_deskew", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_dsk, text="Deskew slanted pages", variable=self.deskew_var,
                         command=self._toggle_deskew).pack(side="left")
        self.deskew_lo = LabeledEntry(row_dsk, "  Min angle (deg):",
                                       default=self.values["deskew_lo"], width=6)
        self.deskew_lo.pack(side="left", padx=(12, 0))
        self.vars["deskew_lo"] = self.deskew_lo.var
        self.deskew_hi = LabeledEntry(row_dsk, "  Max angle (deg):",
                                       default=self.values["deskew_hi"], width=6)
        self.deskew_hi.pack(side="left", padx=(12, 0))
        self.vars["deskew_hi"] = self.deskew_hi.var
        help_icon(row_dsk, "Automatically detects and straightens pages that were scanned "
                            "slightly crooked. Min angle is the smallest tilt worth bothering with "
                            "-- a page tilted less than this is left alone, since real skew that "
                            "small usually isn't worth touching and this avoids nudging pages that "
                            "were already straight. Max angle is the largest tilt still trusted as "
                            "genuine skew -- a page that appears tilted by MORE than this is also "
                            "left alone, since that usually means something else on the page (not "
                            "real skew) confused the detector, and \"correcting\" it would do more "
                            "harm than good. Leave Max angle blank for no upper limit.")
        self._toggle_deskew()

        row_dup = self._row(1)
        row_dup.pack(fill="x", **pad)
        self.drop_duplicates_var = self._v("drop_duplicates",
                                            lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_dup, text="Remove duplicate pages", variable=self.drop_duplicates_var).pack(side="left")
        help_icon(row_dup, "Leaves out a page that repeats one of the 3 pages before it: the same "
                           "image saved twice, or the same page scanned again (a little shifted, "
                           "tilted or lighter). The first copy is kept; the log lists every page "
                           "left out.\n\n"
                           "Different pages that only look alike (the same table layout) are kept.")

        row_blank = self._row(1)
        row_blank.pack(fill="x", **pad)
        ttk.Label(row_blank, text="Empty pages:").pack(side="left")
        self.blank_pages_var = self._v("blank_pages", tk.StringVar)
        blank_pages_box(row_blank, self.blank_pages_var).pack(side="left", padx=(6, 0))
        help_icon(row_blank, BLANK_PAGES_HELP)

        # --- OCR options ---

        row_ocr = self._row(4)
        row_ocr.pack(fill="x", **pad)
        ttk.Label(row_ocr, text="OCR text layer:").pack(side="left")
        # Same display-label <-> stored-code mapping approach as dpi_mode
        # above -- the combobox shows the full descriptive label, while
        # process_scanned_pdf.py's ocr_mode parameter wants the short code
        # ("keep"/"create"/"none"). Lenient on load for the same reason
        # dpi_mode is: accepts either a short code (fresh install /
        # migrated old "keep_ocr" config, see load_config_section) or a
        # previously-saved display string.
        _OCR_MODE_DISPLAY = OCR_MODE_DISPLAY
        self._ocr_mode_display_to_code = {v: k for k, v in _OCR_MODE_DISPLAY.items()}
        self.ocr_mode_var = tk.StringVar()
        self.vars["ocr_mode"] = self.ocr_mode_var
        self.ocr_mode_combo = ttk.Combobox(row_ocr, textvariable=self.ocr_mode_var, state="readonly",
                                            width=36, values=list(_OCR_MODE_DISPLAY.values()))
        initial_raw = self.values["ocr_mode"]
        initial_display = (_OCR_MODE_DISPLAY.get(initial_raw) or
                            (initial_raw if initial_raw in self._ocr_mode_display_to_code
                             else _OCR_MODE_DISPLAY["check"]))
        self.ocr_mode_combo.set(initial_display)
        self.ocr_mode_combo.pack(side="left", padx=(6, 0))
        self.ocr_mode_combo.bind("<<ComboboxSelected>>", lambda e: self._toggle_ocr_mode())
        help_icon(row_ocr,
                  "OCR (Optical Character Recognition) is what makes the text on a scanned page "
                  "searchable, selectable and copyable. This invisible text sits behind the visible scanned "
                  "image: you still see the scan exactly as it looks, but you can also search, select and "
                  "copy the words on it.\n\n"
                  "\"Keep the old text layer\": a PDF's own text layer is kept as it is (always invisible in "
                  "the output, so it never shows through as a ghostly second copy of the words). A PDF without "
                  "one, or a folder of images, gets none.\n\n"
                  "\"Always make a new layer\": the old text layer is removed and a new one is made by the "
                  "program's own OCR engine (Tesseract) from the final page images. Needs Tesseract and the "
                  "language packs for the languages below (see the Prerequisites tab); a missing pack is "
                  "downloaded where possible. Handwritten pages (letters, manuscripts, notes written on a "
                  "form) get no searchable text: Tesseract can't read handwriting and only makes up junk "
                  "words. The printed parts of such a page -- a form's heading, a page number -- stay "
                  "searchable. The page images are never changed.\n\n"
                  "\"New layer only where old is poor\": a few pages are read and compared "
                  "with the old text -- words missing or misread, out of reading order, or in the wrong "
                  "place. A good old layer is kept; a poor one (or none) is replaced.\n\n"
                  "\"Remove the old text layer, make none\": the output has page images only.")

        migrate_lang_values(self.values)
        self.ocr_lang_auto_var = self._v("ocr_lang_auto", lambda value: tk.BooleanVar(value=_to_bool(value)))
        # 1. Auto-detect: how, and among which languages (empty: any)
        row_auto = self._row(4)
        row_auto.pack(fill="x", **pad)
        self.ocr_lang_auto_radio = ttk.Radiobutton(row_auto, text="Auto-detect", value=True,
                                                   variable=self.ocr_lang_auto_var,
                                                   command=self._toggle_ocr_mode)
        self.ocr_lang_auto_radio.pack(side="left")
        self.lang_scope_var = self._v(
            "lang_scope", lambda value: tk.StringVar(value=LANG_SCOPE_DISPLAY.get(
                value, value if value in LANG_SCOPE_DISPLAY.values() else LANG_SCOPE_DISPLAY["book"])))
        self.lang_scope_box = ttk.Combobox(row_auto, textvariable=self.lang_scope_var, state="readonly",
                                           width=10, values=list(LANG_SCOPE_DISPLAY.values()))
        self.lang_scope_box.pack(side="left", padx=(6, 0))
        ttk.Label(row_auto, text="Languages in the books:").pack(side="left", padx=(10, 0))
        self.lang_choices_entry = ttk.Entry(row_auto, textvariable=self._v("lang_choices", tk.StringVar),
                                            width=18)
        self.lang_choices_entry.pack(side="left", padx=(4, 0))
        ttk.Label(row_auto, text="(empty: any)").pack(side="left", padx=(4, 0))
        help_icon(row_auto, LANG_AUTO_HELP)
        ttk.Button(row_auto, text="Language codes...",
                   command=lambda: show_ocr_lang_help(self)).pack(side="left", padx=(8, 0))
        # 2. Manual: one language
        row_manual = self._row(4)
        row_manual.pack(fill="x", **pad)
        self.ocr_lang_manual_radio = ttk.Radiobutton(row_manual, text="Manual, one language:", value=False,
                                                     variable=self.ocr_lang_auto_var,
                                                     command=self._toggle_ocr_mode)
        self.ocr_lang_manual_radio.pack(side="left")
        self.ocr_lang = LabeledEntry(row_manual, "", default=self.values["ocr_lang"], width=6,
                                     tooltip=LANG_MANUAL_HELP)
        self.ocr_lang.pack(side="left")
        self.vars["ocr_lang"] = self.ocr_lang.var
        self._toggle_ocr_mode()

        # (The old two-way "Strategy" setting is replaced by "Content-type detection" above; its stored
        # value is kept only so older settings files still load.)
        self.hybrid_strategy_var = tk.StringVar(value=self.values["hybrid_strategy"])
        self.vars["hybrid_strategy"] = self.hybrid_strategy_var

        # --- Hybrid-only: image options ---

        row_adv = self._row(3, only='hybrid')
        row_adv.pack(fill="x", **pad)
        self.analyze_button = ttk.Button(row_adv, text="Analyze & recommend...", command=self._on_analyze)
        self.analyze_button.pack(side="left")
        help_icon(row_adv, "Measures a sample of the book (about 12 pages, chosen to include the most "
                           "picture-heavy ones) using the settings on this tab, and recommends picture "
                           "settings: it finds the printer's halftone dot screen in the pictures -- "
                           "there's no real detail finer than that screen, so it's the natural resolution "
                           "to store them at -- then trial-compresses the sampled pictures and text and "
                           "projects the whole output file's size for a few routes (compact / balanced / "
                           "high detail, plus your current settings). You compare zoomed previews and "
                           "sizes and pick one; picking fills in the Image options below, nothing starts "
                           "running by itself. Takes about a minute or two. Image folders and PDFs only; "
                           "if the input holds several books, the first one is analyzed.")

        row_fmt = self._row(3, only='hybrid')
        row_fmt.pack(fill="x", **pad)
        ttk.Label(row_fmt, text="Compression format:").pack(side="left")
        self.photo_format_var = self._v("photo_format", tk.StringVar)
        ttk.Radiobutton(row_fmt, text="JPEG2000 (jp2)", variable=self.photo_format_var,
                         value="jp2").pack(side="left", padx=(6, 0))
        ttk.Radiobutton(row_fmt, text="JPEG (jpg)", variable=self.photo_format_var,
                         value="jpg").pack(side="left", padx=(6, 0))

        row_gp = self._row(3, only='hybrid')
        row_gp.pack(fill="x", **pad)
        ttk.Label(row_gp, text="Grey pictures:").pack(side="left")
        self.grey_pictures_var = self._v("grey_pictures", tk.StringVar)
        self._grey_pictures_box = ttk.Combobox(row_gp, textvariable=self.grey_pictures_var, state="readonly",
                                               width=40, values=list(GREY_PICTURES_DISPLAY.values()))
        self._grey_pictures_box.set(GREY_PICTURES_DISPLAY[grey_pictures_code(self.grey_pictures_var.get())])
        self._grey_pictures_box.pack(side="left", padx=(6, 0))
        help_icon(row_gp, GREY_PICTURES_HELP)

        row_q = self._row(3, only='hybrid')
        row_q.pack(fill="x", **pad)
        ttk.Label(row_q, text="Quality (1-10):").pack(side="left")
        self.quality_var = self._v("quality", lambda value: tk.IntVar(value=int(float(value))))
        ttk.Spinbox(row_q, from_=1, to=10, textvariable=self.quality_var, width=5).pack(
            side="left", padx=(6, 0))
        help_icon(row_q, "How hard the photo/picture regions are compressed. 10 is the "
                          "highest quality and the largest file size; 1 is the smallest file "
                          "size and the most visible compression artifacts. This only affects "
                          "picture regions -- the black-and-white text itself is not affected "
                          "by this setting.")

        row_dscl = self._row(3, only='hybrid')
        row_dscl.pack(fill="x", **pad)
        self.downscale_var = self._v("do_downscale", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_dscl, text="Downscale image sections",
                         variable=self.downscale_var, command=self._toggle_downscale).pack(side="left")
        help_icon(row_dscl, "Shrinks picture/photo regions down before compressing them, on top "
                             "of whatever Quality setting is chosen above. Photos are usually "
                             "scanned at a much higher resolution than is actually needed for "
                             "viewing on screen or in print, so this can noticeably reduce file "
                             "size with little to no visible loss. Choose below whether to scale "
                             "down to a specific DPI or to a percentage of the original size; "
                             "leave this unchecked to keep photo regions at their original "
                             "resolution.")

        row_dscl_dpi = self._row(3, only='hybrid')
        row_dscl_dpi.pack(fill="x", **pad)
        # Stores the radio value itself ("dpi"/"percent"), same
        # pattern as messy/mono_force_flatten above -- used directly,
        # never through _to_bool.
        self.downscale_mode_var = tk.StringVar(value=self.values["downscale_mode"])
        self.vars["downscale_mode"] = self.downscale_mode_var
        self.downscale_mode_dpi_radio = ttk.Radiobutton(
            row_dscl_dpi, text="  Scale down to a target DPI:",
            variable=self.downscale_mode_var, value="dpi", command=self._toggle_downscale)
        self.downscale_mode_dpi_radio.pack(side="left")
        self.dpi_threshold = LabeledEntry(row_dscl_dpi, "", default=self.values["dpi_threshold"], width=6)
        self.dpi_threshold.pack(side="left", padx=(6, 0))
        self.vars["dpi_threshold"] = self.dpi_threshold.var

        row_dscl_pct = self._row(3, only='hybrid')
        row_dscl_pct.pack(fill="x", **pad)
        self.downscale_mode_pct_radio = ttk.Radiobutton(
            row_dscl_pct, text="  Scale down to this percentage of original size:",
            variable=self.downscale_mode_var, value="percent", command=self._toggle_downscale)
        self.downscale_mode_pct_radio.pack(side="left")
        self.downscale_percent = LabeledEntry(row_dscl_pct, "", default=self.values["downscale_percent"],
                                                width=6)
        self.downscale_percent.pack(side="left", padx=(6, 0))
        self.vars["downscale_percent"] = self.downscale_percent.var
        ttk.Label(row_dscl_pct, text="%").pack(side="left", padx=(4, 0))
        help_icon(row_dscl_pct, "Shrinks each picture/photo region down to this percentage of "
                                 "its original size. A clean, round fraction like 50% or 25% "
                                 "often removes scan/print artifacts -- things like halftone dot "
                                 "patterns or moire (wavy interference patterns) -- more cleanly "
                                 "than shrinking to a specific DPI number would, since a round "
                                 "fraction lines up evenly with the original dot pattern.")
        self._toggle_downscale()

        # Colour and clean/messy: the Auto tab's own, found per book -- a box of its own

        row_gray = self._row(2, only='hybrid', section=3)
        row_gray.pack(fill="x", **pad)
        self.grayscale_var = self._v("convert_grayscale", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_gray, text="Convert all images to greyscale",
                         variable=self.grayscale_var).pack(side="left")
        help_icon(row_gray, "Removes all color from picture/photo regions (saturation reduced "
                             "to zero), leaving only shades of grey. The black-and-white text "
                             "itself is unaffected either way.")

        row_levels = self._row(2, only='hybrid', section=3)
        row_levels.pack(fill="x", **pad)
        self.auto_levels_var = self._v("auto_levels", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_levels, text="Auto-levels each image",
                         variable=self.auto_levels_var, command=self._toggle_auto_levels).pack(side="left")
        help_icon(row_levels, "Automatically improves brightness and contrast in each picture: "
                               "for every picture, the script measures that picture's own "
                               "actual darkest and lightest pixel and stretches between them so "
                               "the darkest heads toward pure black and the lightest toward pure "
                               "white (done separately for each color), stretching everything "
                               "else proportionally in between. This is fully automatic and "
                               "different for every picture -- the Black/White numbers below are "
                               "NOT levels that get applied as-is. They only set a limit on how "
                               "far this automatic stretch is allowed to go for a picture that is "
                               "naturally low-contrast: Black is the lowest the picture's own "
                               "black point will ever be pushed down to, and White is the highest "
                               "its own white point will ever be pushed up to. A picture that "
                               "already has real dark shadows or bright highlights ignores these "
                               "limits entirely and still gets stretched all the way to solid "
                               "black/white. This tends to make faded or washed-out scans look "
                               "cleaner and more vivid, and it never blends two genuinely "
                               "different shades into one -- see the Black/White/Curve fields "
                               "below for the two settings that control how far it goes.")

        row_levels_mode = self._row(2, only='hybrid', section=3)
        row_levels_mode.pack(fill="x", **pad)
        ttk.Label(row_levels_mode, text="   Black:").pack(side="left")
        self.auto_levels_black_cap = LabeledEntry(row_levels_mode, "",
                                                    default=self.values["auto_levels_black_cap"], width=5)
        self.auto_levels_black_cap.pack(side="left", padx=(6, 0))
        self.vars["auto_levels_black_cap"] = self.auto_levels_black_cap.var

        ttk.Label(row_levels_mode, text="   Curve:").pack(side="left", padx=(16, 0))
        self.auto_levels_curve = LabeledEntry(row_levels_mode, "",
                                                default=self.values["auto_levels_curve"], width=5)
        self.auto_levels_curve.pack(side="left", padx=(6, 0))
        self.vars["auto_levels_curve"] = self.auto_levels_curve.var

        ttk.Label(row_levels_mode, text="   White:").pack(side="left", padx=(16, 0))
        self.auto_levels_white_cap = LabeledEntry(row_levels_mode, "",
                                                    default=self.values["auto_levels_white_cap"], width=5)
        self.auto_levels_white_cap.pack(side="left", padx=(6, 0))
        self.vars["auto_levels_white_cap"] = self.auto_levels_white_cap.var
        help_icon(row_levels_mode,
                  "Black/White: the two settings above control how aggressively Auto-Levels "
                  "is allowed to stretch a picture that's naturally low-contrast (faded, "
                  "washed-out, or just a flat/plain illustration). Every picture's own darkest "
                  "and lightest pixel still gets used when the picture already has real dark "
                  "shadows or bright highlights -- these two numbers only kick in for a picture "
                  "whose whole range sits inside them, which is the case where stretching all "
                  "the way to solid black/white would also blow up whatever fine grain or "
                  "texture happens to sit within that narrow range, making a smooth-looking "
                  "area look grainy or blotchy. Black (default 70) is the lowest value the "
                  "stretch will ever treat as \"this picture's own black point\"; White "
                  "(default 185) is the highest value it will ever treat as \"this picture's "
                  "own white point\". Move them closer together to allow a stronger stretch on "
                  "low-contrast pictures (at some risk of grainy-looking results); move them "
                  "toward 0 and 255 to be more conservative. This never blends two genuinely "
                  "different shades into the same output color, no matter what you set these "
                  "to -- that's a mathematical property of the stretch itself, not something "
                  "these numbers affect.\n\n"
                  "Curve (default 1.0, meaning no change): an optional extra brightening/"
                  "darkening of just the in-between (midtone) shades, applied on top of the "
                  "Black/White stretch above, without moving the black/white points "
                  "themselves. A number above 1.0 brightens the midtones (e.g. 2.0 is a "
                  "noticeably lighter middle); a number below 1.0 darkens them (e.g. 0.5). "
                  "This is the one setting that COULD blend two distinct shades into one if "
                  "pushed hard enough on a picture whose shades are already packed close "
                  "together -- see the checkbox below.")

        row_levels_limit = self._row(2, only='hybrid', section=3)
        row_levels_limit.pack(fill="x", **pad)
        self.auto_levels_limit_curve_var = self._v(
            "auto_levels_limit_curve", lambda value: tk.BooleanVar(value=_to_bool(value)))
        self.auto_levels_limit_curve_check = ttk.Checkbutton(
            row_levels_limit, text="   Lower the curve automatically if needed to avoid blending shades",
            variable=self.auto_levels_limit_curve_var)
        self.auto_levels_limit_curve_check.pack(side="left")
        help_icon(row_levels_limit,
                  "When checked (recommended): if the Curve value you set above would cause "
                  "two genuinely different shades in a particular picture to come out as the "
                  "exact same color, the program automatically eases that picture's curve back "
                  "toward 1.0 (no change) just enough to avoid it -- picture by picture, so a "
                  "picture with plenty of room to spare still gets your full requested curve, "
                  "and only a picture whose shades are packed too tightly gets pulled back. "
                  "When unchecked: your Curve number is applied exactly as typed on every "
                  "picture, even if that would blend some shades together -- for when you've "
                  "decided you want that exact look regardless.")
        self._toggle_auto_levels()

        row_msg = self._row(2, only='hybrid', section=1, order=2)
        row_msg.pack(fill="x", **pad)
        ttk.Label(row_msg, text="Source detection:").pack(side="left")
        # The stored value is the code ("auto"/"clean"/"messy"), not a boolean, so it is used directly
        # rather than through _to_bool; the box shows the readable names.
        self.messy_var = tk.StringVar(value=self.values["messy"])
        self.vars["messy"] = self.messy_var
        names = {"auto": "Detect per book (recommended)", "clean": "Clean", "messy": "Messy"}
        codes = {v: k for k, v in names.items()}
        self._messy_display_var = tk.StringVar(value=names.get(self.messy_var.get(), names["auto"]))
        messy_box = ttk.Combobox(row_msg, textvariable=self._messy_display_var, state="readonly", width=28,
                                 values=list(names.values()))
        messy_box.pack(side="left", padx=(6, 0))
        messy_box.bind("<<ComboboxSelected>>",
                       lambda _e: self.messy_var.set(codes.get(self._messy_display_var.get(), "auto")))
        self.messy_var.trace_add("write", lambda *_: self._messy_display_var.set(
            names.get(self.messy_var.get(), names["auto"])))
        help_icon(row_msg,
                  "How the text is found on a \"Text + pictures\" page.\n\n"
                  "Clean: the scan has already been through a ScanTailor-like tool. Only areas that are strictly "
                  "black and white (black on white, or the reverse), even if the file's colour palette is wider, "
                  "are text and are compressed as JBIG2; everything else is treated as a picture and compressed "
                  "as JPEG. Fastest and exact for scans prepared that way.\n\n"
                  "Messy: no such tool has been used. The page may have a tint or colour cast (aged or yellowed "
                  "paper), the text is not solid black, or the picture content is spread over more than one "
                  "layer. The program works harder to tell the text from the pictures, finds the text areas and "
                  "turns them into pure black and white; the pictures are kept as pictures.\n\n"
                  "Detect per book (recommended): each book is checked first -- clean when the text on its pages "
                  "is already pure black on white, messy as soon as one page has grey text (or when it can't "
                  "tell). A clean book is read through, so this can take a few minutes for a long book. The log "
                  "says what was found.")
        self.messy_var.trace_add("write", lambda *_: self._toggle_dirt())

        # --- Other ---

        row_scratch = ttk.Frame(grp_in)
        row_scratch.pack(fill="x", **pad)
        self.keep_scratch_var = self._v(
            "keep_scratch_folders", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_scratch, text="Keep scratch folders",
                         variable=self.keep_scratch_var).pack(side="left")
        help_icon(row_scratch, "Keeps the intermediate working folders -- the per-page text "
                                "stencils and extracted photo regions -- next to the output file "
                                "after processing finishes, in a folder named "
                                "\"<output>_scratch\", instead of deleting them. Useful for "
                                "inspecting exactly what the program produced for each page before "
                                "final compression. Leave this off for normal use -- the folders "
                                "are deleted automatically and otherwise just take up extra disk "
                                "space.")

        # this tab's own jobs only: Auto always detects covers (user, 2026-10-29 -- the box
        # left off here after a Hybrid job made a whole Auto run keep no covers: Ouspensky's
        # colour covers came out black and white)
        row_cov = self._row(1)
        row_cov.pack(fill="x", **pad)
        # a new key: the old "keep_covers" box meant something narrower, and its saved "off"
        # would now mean "no covers at all"
        self.keep_covers_var = self._v("detect_covers", lambda value: tk.BooleanVar(value=_to_bool(value)))
        ttk.Checkbutton(row_cov, text="Detect and keep covers",
                         variable=self.keep_covers_var).pack(side="left")
        help_icon(row_cov, "Looks at the first two and last two pages for covers -- in colour, a "
                            "picture, a dark board, or a large black-and-white drawing on the very "
                            "first or last page (the paper's own yellowish tint doesn't count as "
                            "colour). A cover is not processed like the text pages:\n\n"
                            "  - already a compact image (JPEG or JPEG 2000, 500 KB at most): copied "
                            "into the new file as it is;\n"
                            "  - otherwise: saved again as JPEG at 70% quality (at most 300 dpi).\n\n"
                            "Either way a cover is shown no larger than the text pages (by its DPI -- "
                            "its pixels are not resampled).\n\n"
                            "Unticked, no page is treated as a cover: the first and last pages go "
                            "through like all the others.")

        # The reset button, under the last stage
        row_reset = ttk.Frame(outer)
        row_reset.pack(fill="x", **pad)
        ttk.Button(row_reset, text="Reset all settings to defaults", command=self._on_reset).pack(side="left")
        self.treatment_var.trace_add("write", lambda *_: self._apply_states())
        self._apply_states()

        # No per-tab run button: the shared "Queue/Start" button (App's
        # control row, next to Pause/Stop) submits whichever tab is showing.

    def _toggle_text_compression(self):
        chunks = self._tc_display_to_code.get(self.text_compression_var.get(), "one") == "chunks"
        self.text_chunk_pages.set_enabled(chunks)
        self.text_chunk_label.configure(foreground="" if chunks else "#999999")

    def _text_chunk_pages_value(self):
        try:
            return max(1, min(psp.JBIG2_MAX_BATCH_SIZE, int(float(self.text_chunk_pages.get()))))
        except ValueError:
            return psp.JBIG2_BATCH_SIZE

    def _on_analyze_text(self):
        params = self._collect_params()
        if params is None:
            return
        try:
            import text_advisor
        except Exception as e:
            messagebox.showerror("Analyzer unavailable", f"Couldn't load text_advisor.py:\n{e}")
            return
        settings = dict(
            mode=self.mode, dpi_mode=params["dpi_mode"], assumed_page_size=params["assumed_page_size"],
            do_deskew=params["do_deskew"], deskew_lo=params["deskew_lo"], deskew_hi=params["deskew_hi"],
            messy=params.get("messy", False) in (True, "auto"), use_top_layer=params.get("hybrid_use_top_layer", False),
            jbig2_path=None, despeckle_max_px=params["despeckle_max_px"],
            near_text_max_px=params["near_text_max_px"])
        busy_at_start = self.app.is_running()
        run_analysis_with_progress(
            self, self.tc_analyze_button,
            lambda progress, cancel: text_advisor.analyze(params["input_path"], params["recursive"],
                                                          params["page_range"], settings, progress=progress,
                                                          cancel_event=cancel),
            text_advisor.Cancelled,
            lambda result: show_text_recommendation(
                self, dict(result, machine_busy=busy_at_start or self.app.is_running()), text_advisor))

    def apply_text_compression(self, chunk, one):
        if one:
            self.text_compression_var.set("One dictionary per book")
        else:
            self.text_compression_var.set("Chunks of")
            self.text_chunk_pages.var.set(str(chunk))
        self._toggle_text_compression()

    def _toggle_ocr_mode(self):
        on = self._ocr_mode_display_to_code.get(self.ocr_mode_var.get()) in ("create", "check")
        for radio in (self.ocr_lang_auto_radio, self.ocr_lang_manual_radio):
            radio.configure(state="normal" if on else "disabled")
        detect = on and self.ocr_lang_auto_var.get()
        self.ocr_lang.set_enabled(on and not self.ocr_lang_auto_var.get())
        self.lang_scope_box.configure(state="readonly" if detect else "disabled")
        self.lang_choices_entry.configure(state="normal" if detect else "disabled")

    def _toggle_deskew(self):
        on = self.deskew_var.get()
        self.deskew_lo.set_enabled(on)
        self.deskew_hi.set_enabled(on)

    def _toggle_downscale(self):
        on = self.downscale_var.get()
        self.downscale_mode_dpi_radio.configure(state=("normal" if on else "disabled"))
        self.downscale_mode_pct_radio.configure(state=("normal" if on else "disabled"))
        mode = self.downscale_mode_var.get()
        self.dpi_threshold.set_enabled(on and mode == "dpi")
        self.downscale_percent.set_enabled(on and mode == "percent")

    def _toggle_dirt(self):
        """"Page dirt" is live except for text + pictures with "Clean" (a clean book's text is
        already pure black and white)."""
        on = not (self.treatment_var.get() == "hybrid" and self.messy_var.get() == "clean")
        self._dirt_label.configure(state="normal" if on else "disabled")
        self._dirt_scale.configure(state="normal" if on else "disabled",
                                   fg=self._dirt_scale_fg if on else "#a0a0a0")
        self._dirt_button.configure(state="normal" if on else "disabled")

    def _toggle_auto_levels(self):
        on = self.auto_levels_var.get()
        self.auto_levels_black_cap.set_enabled(on)
        self.auto_levels_white_cap.set_enabled(on)
        self.auto_levels_curve.set_enabled(on)
        self.auto_levels_limit_curve_check.configure(state=("normal" if on else "disabled"))

    def _browse_folder(self):
        d = filedialog.askdirectory(title="Select input folder")
        if d:
            self.input_var.set(d)

    def _browse_file(self):
        f = filedialog.askopenfilename(
            title="Select input file",
            filetypes=[("PDF / DjVu", "*.pdf *.djvu *.djv"), ("All files", "*.*")])
        if f:
            self.input_var.set(f)

    # -- config persistence ---------------------------------------------
    def _install_autosave(self):
        """Every tracked variable writes config.ini on change -- covers
        both direct edits (checkbuttons, radiobuttons, spinbox) and text
        entries (StringVar updates on every keystroke, which is fine;
        writing a small INI file is cheap enough not to matter)."""
        for var in self.vars.values():
            var.trace_add("write", lambda *_args: self.app.save_config())

    def get_config_dict(self):
        return {key: str(var.get()) for key, var in self.vars.items()}

    # -- collecting params ----------------------------------------------
    def _collect_params(self, force_mode=None):
        """The settings on this tab as a run's params dict -- or None (after telling the user why)
        if the input path is unusable. Used by "Analyze & recommend", so the analysis measures
        exactly what a MANUAL run would do."""
        input_path = self.input_var.get().strip()
        if not input_path:
            messagebox.showerror("Missing input", "Choose an input file or folder first.")
            return None
        if not os.path.exists(input_path):
            messagebox.showerror("Not found", f"This path doesn't exist:\n{input_path}")
            return None
        return self.settings_params(input_path, force_mode)

    def language_problem(self):
        """None, or what is wrong with this tab's language boxes (checked before queueing)."""
        return check_language(self.ocr_lang_auto_var.get(), self.ocr_lang.get(),
                              self.vars["lang_choices"].get())

    def settings_params(self, input_path, force_mode=None):
        """This tab's boxes as a run's params dict (whatever the stages say)."""
        return params_from_values(self.get_config_dict(), input_path, self.recursive_var.get(),
                                  force_mode or self.treatment_var.get())

    # -- Analyze & recommend (Hybrid) ----------------------------------
    def _on_analyze(self):
        params = self._collect_params("hybrid")
        if params is None:
            return
        try:
            import hybrid_advisor
        except Exception as e:
            messagebox.showerror("Analyzer unavailable", f"Couldn't load hybrid_advisor.py:\n{e}")
            return
        settings = dict(
            convert_grayscale=params["convert_grayscale"], auto_levels=params["auto_levels"],
            black_cap=params["auto_levels_black_cap"], white_cap=params["auto_levels_white_cap"],
            gamma=params["auto_levels_curve"], limit_curve=params["auto_levels_limit_curve"],
            dpi_mode=params["dpi_mode"], assumed_page_size=params["assumed_page_size"],
            do_deskew=params["do_deskew"], deskew_lo=params["deskew_lo"], deskew_hi=params["deskew_hi"],
            messy=params["messy"] in (True, "auto"), use_top_layer=params["hybrid_use_top_layer"],
            keep_covers=params["keep_covers"], ocr_mode=params["ocr_mode"],
            current_route=dict(format=params["photo_format"], quality=params["quality"],
                               do_downscale=params["do_downscale"], mode=params["downscale_mode"],
                               dpi=params["dpi_threshold"], percent=params["downscale_percent"]))

        try:
            info = hybrid_advisor.count_pages(params["input_path"], params["recursive"])
        except Exception:
            info = None
        choice = ask_analysis_pages(self, info[2] if info else None, getattr(self, "_analysis_choice", None))
        if choice is None:
            return
        self._analysis_choice = choice
        sample_mode, sample_arg = choice

        run_analysis_with_progress(
            self, self.analyze_button,
            lambda progress, cancel: hybrid_advisor.analyze(params["input_path"], params["recursive"],
                                                            params["page_range"], settings, progress=progress,
                                                            cancel_event=cancel, sample_mode=sample_mode,
                                                            sample_arg=sample_arg),
            hybrid_advisor.Cancelled,
            lambda result: show_recommendations(self, result, hybrid_advisor))

        self.after(150, poll)

    def apply_advisor_route(self, route):
        """Fills in this tab's Image options from a recommended route."""
        self.photo_format_var.set(route["format"])
        self.quality_var.set(int(route["quality"]))
        self.downscale_var.set(bool(route["do_downscale"]))
        if route["do_downscale"]:
            self.downscale_mode_var.set("dpi")
            self.dpi_threshold.var.set(f"{route['dpi']:.0f}")
        self._toggle_downscale()

    # =====================================================================
    # Stages: the four boxes, their pulldowns, what each state greys out
    # =====================================================================
    STAGE_HELP = {
        1: ("What the file is and which pages it has: page range, scan resolution, duplicate pages, empty "
            "pages, covers.\n\n"
            "MANUAL: your choices below.\n"
            "AUTO: covers are detected and kept; empty pages are deleted only where they break the page "
            "numbering; duplicate pages are kept.\n"
            "OFF: no checks -- every page is kept as it comes (the scan resolution is still read, the later "
            "stages need it)."),
        2: ("Makes the new page images: separating text from pictures, cleaning, straightening, cropping, "
            "turning and splitting pages.\n\n"
            "MANUAL: your choices below.\n"
            "AUTO: each book is looked at first (a minute or two) and treated as it needs: black and white "
            "only, or text + pictures with grey or colour pictures, clean or messy scan, pages straightened "
            "and turned, two-page spreads split. Pages that are already black and white keep their pixels. "
            "A book that is already in its final form is only optimized or only OCRed.\n"
            "OFF: the pages are taken as they are -- nothing is straightened, cleaned, cropped, turned or "
            "resized. Pages that are already black and white are then compressed (Stage 3); a book with any "
            "other page is left out."),
        3: ("How the pages are stored: JBIG2 for the black-and-white text, JPEG or JPEG 2000 for pictures, "
            "picture resolution.\n\n"
            "MANUAL: your choices below.\n"
            "AUTO: one JBIG2 dictionary per book with letter matching chosen from the letter size; "
            "pictures as JPEG at their own resolution up to " + str(AUTO_PICTURE_DPI) + " dpi, finer ones brought down to " + str(AUTO_PICTURE_DPI) + " (type 300 in MANUAL for fine engravings and lithographs); covers at most 300 dpi.\n"
            "OFF: nothing is compressed. Only possible together with Stage 2 OFF: then only the OCR is "
            "done and the pages are not touched."),
        4: ("The searchable text behind the page images.\n\n"
            "MANUAL: your choices below.\n"
            "AUTO: a text layer the PDF already has is kept when a check finds it good; otherwise a new "
            "one is made. The language is detected from the pages.\n"
            "OFF: no OCR work. A text layer the input has is kept; an input without one (a PDF with no "
            "OCR, a folder of images) comes out without text."),
    }
    STAGE_NOTE = {"manual": "", "auto": "The app decides each setting in this stage for each book.",
                  "off": "This stage is skipped."}

    def _build_stage_boxes(self, outer):
        pad = FIELD_PAD
        self.stage_boxes, self.stage_vars, self.stage_notes = {}, {}, {}
        self._rows_by_stage = {1: [], 2: [], 3: [], 4: []}
        for s in (1, 2, 3, 4):
            group = FlowGroup(outer, text="")
            head = ttk.Frame(outer)
            ttk.Label(head, text=STAGE_TITLES[s], font=("Segoe UI", 11, "bold")).pack(side="left")
            var = tk.StringVar(value=_stage_display(self.values[f"stage{s}"]))
            self.stage_vars[s] = var
            self.vars[f"stage{s}"] = var
            combo = ttk.Combobox(head, textvariable=var, state="readonly", width=9,
                                 font=("Segoe UI", 11, "bold"), values=[STAGE_DISPLAY[c] for c in STAGE_CODES])
            combo.pack(side="left", padx=(10, 4))
            combo.bind("<<ComboboxSelected>>", lambda _e: self._apply_states())
            help_icon(head, self.STAGE_HELP[s])
            note = tk.StringVar()
            self.stage_notes[s] = note
            ttk.Label(head, textvariable=note, foreground="#666666").pack(side="left", padx=(10, 0))
            group.box.configure(labelwidget=head)
            group.pack(fill="x", **pad)
            self.stage_boxes[s] = group

    @property
    def mode(self):
        """"mono" or "hybrid": the page treatment chosen in Stage 2."""
        return self.treatment_var.get()

    def stage_modes(self):
        return {s: self.stage_vars[s].get().strip().lower() for s in (1, 2, 3, 4)}

    @staticmethod
    def _walk(widget):
        yield widget
        for child in widget.winfo_children():
            yield from ProcessTab._walk(child)

    @classmethod
    def _set_tree_state(cls, widget, enabled):
        for w in cls._walk(widget):
            if isinstance(w, tk.Scale):
                w.configure(state="normal" if enabled else "disabled")
            elif isinstance(w, ttk.Label):
                if str(w.cget("cursor")) == "question_arrow":      # the (?) icons stay readable
                    continue
                w.state(["!disabled"] if enabled else ["disabled"])
            elif isinstance(w, (ttk.Entry, ttk.Combobox, ttk.Checkbutton, ttk.Radiobutton, ttk.Button,
                                ttk.Spinbox)):
                w.state(["!disabled"] if enabled else ["disabled"])

    def _apply_states(self):
        """Greys out what a stage's state or the page treatment makes unused. A stage that is not
        MANUAL is greyed out whole; in a MANUAL stage the rows for the other page treatment are,
        and each row's own dependent boxes (ticked or not) are put right again."""
        modes = self.stage_modes()
        treat = self.treatment_var.get()
        for s, rows in self._rows_by_stage.items():
            for row in rows:
                live = modes[s] == "manual" and getattr(row, "only", None) in (None, treat)
                if live:
                    self._set_tree_state(row, True)
        for toggle in (self._toggle_text_compression, self._toggle_deskew, self._toggle_downscale,
                       self._toggle_auto_levels, self._toggle_dirt, self._toggle_ocr_mode, self._toggle_thr):
            toggle()
        for s, rows in self._rows_by_stage.items():
            for row in rows:
                live = modes[s] == "manual" and getattr(row, "only", None) in (None, treat)
                if not live:
                    self._set_tree_state(row, False)
        problem = stage_problem(modes, self._ocr_mode_display_to_code.get(self.ocr_mode_var.get(), "check"))
        for s in (1, 2, 3, 4):
            text = self.STAGE_NOTE[modes[s]]
            if s == 3 and problem and modes[3] == "off":
                text = "Stage 2 makes new pages that need compressing: turn this stage on, or Stage 2 off."
            self.stage_notes[s].set(text)

    def _on_reset(self):
        if messagebox.askyesno("Reset to defaults",
                               "Put every setting in the app back to its default value? This covers all the "
                               "options on this tab and the queue's \"Parallel documents\" and \"Priority\".\n\n"
                               "The input path and \"Recurse into subfolders\" stay as they are."):
            self.reset_to_defaults()
            self.app.reset_queue_settings()

    def reset_to_defaults(self):
        D = PROCESS_DEFAULTS
        shown = {"dpi_mode": DPI_MODE_DISPLAY, "text_compression": TC_DISPLAY, "ocr_mode": OCR_MODE_DISPLAY,
                 "lang_scope": LANG_SCOPE_DISPLAY, "split_spreads": SPLIT_DISPLAY,
                 "blank_pages": BLANK_PAGES_DISPLAY, "grey_pictures": GREY_PICTURES_DISPLAY,
                 "stage1": STAGE_DISPLAY, "stage2": STAGE_DISPLAY, "stage3": STAGE_DISPLAY,
                 "stage4": STAGE_DISPLAY}
        for key, var in self.vars.items():
            if key in ("input_path", "recursive") or key not in D:
                continue
            val = D[key]
            if key in shown:
                val = shown[key].get(val, val)
            if isinstance(var, tk.BooleanVar):
                var.set(_to_bool(val))
            elif isinstance(var, tk.IntVar):
                var.set(int(float(val)))
            else:
                var.set(str(val))
        self._apply_states()

    # -- running -------------------------------------------------------
    def _ocr_choice(self):
        return self._ocr_mode_display_to_code.get(self.ocr_mode_var.get(), "check")

    def _on_run(self):
        app = self.app
        if app.prereq_tab._busy:
            messagebox.showwarning("Busy", "A prerequisite check/install is currently running "
                                   "-- wait for it to finish first.")
            return
        path = self.input_var.get().strip()
        if not path:
            messagebox.showerror("Missing input", "Choose an input file or folder first.")
            return
        if not os.path.exists(path):
            messagebox.showerror("Not found", f"This path doesn't exist:\n{path}")
            return
        modes = self.stage_modes()
        problem = stage_problem(modes, self._ocr_choice())
        if problem:
            messagebox.showerror("Stages", problem)
            return
        if modes[4] == "manual" and self._ocr_choice() in ("create", "check"):
            problem = self.language_problem()
            if problem:
                messagebox.showerror("Language", problem)
                return
        cur = self.get_config_dict()
        if modes[2] == "manual" and self.treatment_var.get() == "hybrid" and self.auto_levels_var.get():
            black = parse_float_or_none(self.auto_levels_black_cap.get(), default=70.0)
            white = parse_float_or_none(self.auto_levels_white_cap.get(), default=185.0)
            if (black or 0.0) >= (white or 255.0):
                messagebox.showwarning("Auto-levels Black/White",
                                       f"Black ({black or 0:.0f}) must be lower than White ({white or 255:.0f}) "
                                       "-- using the defaults 70/185 instead.")
        recursive = self.recursive_var.get()
        if modes[2] == "off" and modes[3] == "off":
            app.enqueue_job(ocr_only_params(path, recursive, modes, cur), app.queue_button)
            return
        if needs_book_check(modes):
            tree_info = scan_input_tree(path, recursive=recursive)
            books = Job._build_job_list(Job.__new__(Job), tree_info, path)
            if not books:
                messagebox.showinfo("Nothing found", "No PDFs, DjVu files or image folders found there.")
                return
            snapshot = dict(modes=modes, values=cur)       # the settings as they are now, for every book
            for b in books:
                b["snapshot"] = snapshot
            if not app.add_auto_books(books):
                messagebox.showinfo("Nothing new", "Those books are already in the queue.")
            return
        _plan, params, _note = resolve_book(modes, cur, None, path, recursive)
        app.enqueue_job(params, app.queue_button)

    # -- looking at the books (a stage on AUTO, or Stage 2 OFF) ------------
    CHECKED_AHEAD = 2     # books looked at and waiting to start: more kept every core busy sampling pages

    def tick(self):
        """From the queue's poll: if few enough books are ready above the first book not looked
        at yet, it is that book's turn. Going by the queue's own order, a book moved to the top
        is the next one looked at."""
        if self._checking is not None or self.app.paused:
            return
        ready = 0
        for item_id, jb in zip(self.app.queue_item_ids, self.app.queue_jobs):
            if jb.get("auto_held"):
                if ready < self.CHECKED_AHEAD:
                    cancel = threading.Event()
                    self._checking = (item_id, cancel)
                    self.app.queue_tree.item(item_id, text=f"{self.app._QUEUE_GLYPH['pending']} {jb['label']}  (checking...)")
                    threading.Thread(target=self._check_worker, args=(item_id, jb, cancel), daemon=True).start()
                return
            if jb.get("status") == "pending":
                ready += 1

    def cancel_check(self, item_id=None):
        """Stops the look at this book (or at whichever is being looked at). The sample-page
        workers end with it (book_classifier terminates its pool on cancel)."""
        if self._checking is not None and item_id in (None, self._checking[0]):
            self._checking[1].set()
            self.app._unfreeze_workers()   # frozen by Pause they couldn't be ended; refrozen if still needed

    def _check_worker(self, item_id, jb, cancel):
        """On its own thread; the result goes to the Tk thread through the app's queue."""
        import book_classifier as BC
        snap = jb["snapshot"]
        modes = snap["modes"]
        sample = None
        try:
            if jb["kind"] == "djvu" and modes[2] == "off":
                result = dict(plan="skip", params=None, note="a DjVu book can only be compressed after "
                                                              "Stage 2 has made its pages: turn Stage 2 on")
            else:
                look_at = jb["in_path"]
                if jb["kind"] == "djvu":
                    sample = look_at = djvu_sample_folder(jb["in_path"], cancel)
                r = BC.classify(look_at, cancel_event=cancel, on_worker=end_with_app,
                                max_workers=4 if self.app.subs else None)
                if jb["kind"] == "djvu":
                    r = dict(r, kind="hybrid" if r.get("kind") == "hybrid" else "mono", ocr_only=False)
                plan, params, note = resolve_book(modes, snap["values"], r, jb["in_path"])
                result = dict(plan=plan, params=params, note=note)
        except BC.Cancelled:
            result = None
        except Exception as e:
            result = dict(plan="skip", params=None, note=f"couldn't check this book ({type(e).__name__}: {e})")
        finally:
            if sample:
                shutil.rmtree(sample, ignore_errors=True)
        self.app.q.put(("auto_checked", (item_id, jb, result)))

    def check_finished(self, item_id, jb, result):
        self._checking = None
        if result is None or not jb.get("auto_held"):
            return    # stopped, or deleted from the queue
        if result["plan"] == "skip":
            self.app.settle_auto_book(item_id, jb, "failed")
            self.app._append_log(f"!! Left out {jb['label']}: {result['note']}")
            return
        self.app._append_log(f"-- {jb['label']}: {PROCESS_PLAN_LABELS[result['plan']]}"
                             f"{' -- ' + result['note'] if result['note'] else ''} --")
        params = result["params"]
        params["recursive"] = False
        self.app.start_auto_book(item_id, jb, params)


def redo_ocr_job_list(input_path, recursive, log):
    """The OCR tab's books: every PDF found -- a processed output ("x_processed.pdf") rather
    than its scan when both are there (the output is what goes to the Library), never the
    OCR tab's own outputs ("x_ocr.pdf"), and none whose output is already there and newer
    (a stopped run picks up where it left off)."""
    import ocr_redo
    if os.path.isfile(input_path):
        files = [input_path]
    else:
        files = []
        walk = os.walk(input_path) if recursive else [(input_path, None, os.listdir(input_path))]
        for d, dirs, names in walk:
            if dirs is not None:
                dirs[:] = sorted(x for x in dirs if x.lower() not in psp.SKIP_FOLDERS)
            pdfs = {n.lower(): n for n in names if n.lower().endswith(".pdf")}
            for low, n in sorted(pdfs.items()):
                if re.search(r"_processed(_\d+)?\.pdf$", low):
                    files.append(os.path.join(d, n))
                elif not psp.is_output_pdf(n) and low[:-4] + "_processed.pdf" not in pdfs:
                    files.append(os.path.join(d, n))
    jobs, done = [], 0
    for f in files:
        out = ocr_redo.ocr_output_path(f)
        if os.path.exists(out) and os.path.getmtime(out) >= os.path.getmtime(f):
            done += 1
            continue
        jobs.append(dict(kind="redo_ocr", in_path=f, out_path=out, label=short_name(f),
                         display=queue_display_name(f, 2)))
    if done:
        log(f"({done} PDF(s) skipped: their \"_ocr.pdf\" is already there)")
    return jobs


class PrerequisitesTab(ttk.Frame):
    """First tab (to the left of Monochrome/Hybrid), added directly by
    request: "make all prerequisites be checked by the GUI upon
    loading... add a tab... buttons... check just verifies and
    displays... install can install it... for dummies" -- prompted by a
    real case where Tesseract-OCR being silently missing degraded output
    for months across multiple "fixed" bug reports before anyone thought
    to check whether it was even installed (see process_scanned_pdf.py's
    check_tesseract_availability docstring). One row per entry in psp.
    get_prerequisite_checks(), each with a live status indicator, a
    Check button, and (where an automatic install is possible at all) an
    Install button.

    Every check/install call runs in a background thread, never on the
    Tk main thread: an apt-get/brew/winget/MSYS2-build call can take
    anywhere from instant to several minutes, and blocking the UI thread
    for that long would freeze the whole window with no way to tell it
    apart from a genuine crash. Output is routed through the same
    self.app.q queue the conversion jobs already use (see App._poll_
    queue), so it lands in the same shared Log box everyone already
    watches during a run, and a running prerequisite action mutually
    excludes a conversion job (see App.enqueue_job's own busy check) since
    both would otherwise interleave their output in that one shared box."""

    def __init__(self, parent, app):
        super().__init__(parent)
        self.app = app
        self._busy = False
        self.rows = {}
        self._build()

    def _build(self):
        intro = ttk.Label(
            self, wraplength=820, justify="left",
            text="Everything this program needs, in one place. \"Check\" reports whether "
                 "something is installed; \"Install\" tries to install it automatically. "
                 "Results appear in the Log box below. This runs automatically once when "
                 "the program starts, so you don't have to come here unless something's "
                 "missing.")
        intro.pack(fill="x", padx=12, pady=(14, 10))

        header = ttk.Frame(self)
        header.pack(fill="x", padx=12)
        self.check_all_btn = ttk.Button(header, text="Check All", command=self.check_all)
        self.check_all_btn.pack(side="left")
        self.install_all_btn = ttk.Button(header, text="Install All Missing",
                                           command=self.install_all_missing)
        self.install_all_btn.pack(side="left", padx=(8, 0))

        rows_frame = ttk.Frame(self)
        rows_frame.pack(fill="x", padx=12, pady=(14, 12))

        for entry in psp.get_prerequisite_checks():
            key = entry["key"]
            tag = "Required" if entry["required"] else "Optional"
            row = ttk.Frame(rows_frame)
            row.pack(fill="x", pady=5)

            status_var = tk.StringVar(value="?")
            status_lbl = ttk.Label(row, textvariable=status_var, width=3, anchor="center",
                                    font=("TkDefaultFont", 11, "bold"))
            status_lbl.pack(side="left")

            ttk.Label(row, text=f"{entry['label']}  [{tag}]", wraplength=580,
                      justify="left").pack(side="left", padx=(6, 10), fill="x", expand=True)

            install_btn = None
            if entry["install"] is not None:
                install_btn = ttk.Button(row, text="Install", width=9,
                                          command=lambda k=key: self.run_install(k))
                install_btn.pack(side="right")
            check_btn = ttk.Button(row, text="Check", width=9,
                                    command=lambda k=key: self.run_check(k))
            check_btn.pack(side="right", padx=(0, 4) if install_btn is not None else 0)

            self.rows[key] = {"status_var": status_var, "status_lbl": status_lbl,
                               "check_btn": check_btn, "install_btn": install_btn}

    # -- status/busy bookkeeping ------------------------------------------
    def _set_status(self, key, ok):
        row = self.rows.get(key)
        if not row:
            return
        if ok:
            row["status_var"].set("OK")
            row["status_lbl"].configure(foreground="#2e7d32")
        else:
            row["status_var"].set("X")
            row["status_lbl"].configure(foreground="#c62828")

    def _set_busy(self, busy):
        self._busy = busy
        state = "disabled" if busy else "normal"
        self.check_all_btn.configure(state=state)
        self.install_all_btn.configure(state=state)
        for row in self.rows.values():
            row["check_btn"].configure(state=state)
            if row["install_btn"] is not None:
                row["install_btn"].configure(state=state)

    def _log(self, msg):
        self.app.q.put(("log", msg))

    def _run_in_background(self, fn):
        if self._busy:
            return
        if self.app.is_running():
            messagebox.showwarning("Busy", "A conversion job is currently running -- wait for "
                                    "it to finish first.")
            return
        self._set_busy(True)

        def worker():
            try:
                fn()
            finally:
                self.app.q.put(("prereq_done", None))

        threading.Thread(target=worker, daemon=True).start()

    # -- actions ------------------------------------------------------
    def run_check(self, key):
        entry = next(e for e in psp.get_prerequisite_checks() if e["key"] == key)

        def fn():
            ok = entry["check"](self._log)
            self.app.q.put(("prereq_status", (key, ok)))

        self._run_in_background(fn)

    def run_install(self, key):
        entry = next(e for e in psp.get_prerequisite_checks() if e["key"] == key)
        if entry["install"] is None:
            return

        def fn():
            self._log(f"-- Installing: {entry['label']} --")
            ok = entry["install"](self._log)
            self.app.q.put(("prereq_status", (key, ok)))

        self._run_in_background(fn)

    def check_all(self, announce=True):
        entries = psp.get_prerequisite_checks()

        def fn():
            if announce:
                self._log("=== Checking prerequisites ===")
            for entry in entries:
                ok = entry["check"](self._log)
                self.app.q.put(("prereq_status", (entry["key"], ok)))

        self._run_in_background(fn)

    def install_all_missing(self):
        entries = psp.get_prerequisite_checks()

        def fn():
            self._log("=== Installing missing prerequisites ===")
            any_missing = False
            for entry in entries:
                if entry["install"] is None:
                    continue
                if entry["check"](lambda _m: None):
                    self.app.q.put(("prereq_status", (entry["key"], True)))
                    continue
                any_missing = True
                self._log(f"-- Installing: {entry['label']} --")
                ok = entry["install"](self._log)
                self.app.q.put(("prereq_status", (entry["key"], ok)))
            if not any_missing:
                self._log("Nothing to install -- everything installable was already found.")

        self._run_in_background(fn)


class ColourButton(tk.Button):
    """A coloured button that fades to grey while disabled (a tk.Button keeps its colour when
    disabled, so a disabled Stop still looked live). configure(state=...) is all callers use."""

    def __init__(self, master, **kw):
        self._live = (kw.get("bg"), kw.get("fg"))
        super().__init__(master, **kw)
        self._recolour()

    def _recolour(self):
        live = str(super().cget("state")) != "disabled"
        super().configure(bg=self._live[0] if live else "#e6e9ed", fg=self._live[1] if live else "#8a96a3")

    def configure(self, cnf=None, **kw):
        out = super().configure(cnf, **kw)
        if "state" in kw or (isinstance(cnf, dict) and "state" in cnf):
            self._recolour()
        return out

    config = configure


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        style_group_boxes(self)
        style_disabled_text(self)
        style_scrollbars(self)
        self.title("Scanned Document Processor")
        # opens at 80% of the screen in both directions, centred
        sw, sh = self.winfo_screenwidth(), self.winfo_screenheight()
        ww, wh = max(860, int(sw * 0.8)), max(560, int(sh * 0.8))
        self.geometry(f"{ww}x{wh}+{max(0, (sw - ww) // 2)}+{max(0, (sh - wh) // 3)}")
        self.minsize(860, 560)

        self.q = queue.Queue()
        self.active_run_button = None
        self.log_file_path = None
        self.queue_jobs = []      # list of dicts, index-aligned with queue_item_ids (see _add_placeholder_row / _replace_placeholder_with_jobs)
        self.page_counts = {}     # book path -> pages (counted in the background)
        self.doc_fraction = {}    # running book path -> 0-1, from its log lines
        self._count_q = queue.Queue()
        self._rate_samples = []   # (time, pages done) while not paused, for the time estimate
        self._cleared_pages = 0.0 # finished books removed with "Clear Completed" still count as done
        threading.Thread(target=self._page_count_worker, daemon=True).start()
        self.queue_item_ids = []
        # Every submission currently running, by its sequence number: its
        # Job thread, its own JobControl (Pause/Stop apply to all of them),
        # its queue rows (placeholder until its file list arrives, then one
        # row per document), deleted paths, cancel event and progress.
        # Submissions no longer wait for each other: each starts at once,
        # and its documents wait for a free slot in self.slots, which all
        # submissions share ("Parallel documents") -- first come, first
        # served, in queue order.
        self.subs = {}
        self.slots = SlotManager(1)
        self.paused = False
        self._frozen_pids = set()   # worker processes frozen by Pause
        self.protocol("WM_DELETE_WINDOW", self._on_window_close)
        self._submission_seq = 0

        # How many of the currently-running submission's own books to
        # process at once (see the queue panel's "Parallel documents"
        # field, built in _build_queue_panel, and Job._run_inner's own use
        # of this). Loaded from config.ini's own small [queue] section --
        # a separate section from [mono]/[hybrid] since this is a queue-
        # wide setting, not tied to either mode's own form. Defaults to
        # "1" (fully sequential, identical to every existing installation's
        # current behavior) if config.ini doesn't exist yet or has no
        # [queue] section, same "an old/missing config.ini just falls back
        # to the hardcoded default" pattern load_config_section already
        # uses for [mono]/[hybrid].
        initial_parallel_jobs = "1"
        if os.path.isfile(CONFIG_PATH):
            parser = configparser.ConfigParser()
            try:
                read_config(parser)
                if parser.has_option("queue", "parallel_jobs"):
                    initial_parallel_jobs = parser.get("queue", "parallel_jobs")
            except (configparser.Error, OSError):
                pass
        self.parallel_jobs_var = tk.StringVar(value=str(_clamp_parallel_jobs(initial_parallel_jobs)))
        initial_priority = "low"
        if os.path.isfile(CONFIG_PATH):
            parser = configparser.ConfigParser()
            try:
                read_config(parser)
                if parser.get("queue", "priority", fallback="low") in PRIORITY_DISPLAY:
                    initial_priority = parser.get("queue", "priority")
            except (configparser.Error, OSError):
                pass
        self.priority_var = tk.StringVar(value=PRIORITY_DISPLAY[initial_priority])
        os.environ[psp.PRIORITY_ENV] = initial_priority
        self._priority_tick = 0
        self.slots.set_capacity(_clamp_parallel_jobs(initial_parallel_jobs))

        self._build()
        self._fit_default_geometry()
        self.after(100, self._poll_queue)
        # Auto-run once on load (per direct request: "make all
        # prerequisites be checked by the GUI upon loading") -- delayed
        # slightly so the window is fully drawn first, same pattern as
        # this file's own screenshot-testing driver uses elsewhere.
        self.after(300, lambda: self.prereq_tab.check_all())

    def _build(self):
        # Two side-by-side columns spanning the whole window: the existing
        # notebook + Pause/Stop/progress/log on the left (unchanged in
        # spirit, just reparented from `self` to `left`), and the job
        # queue panel on the right, per direct request ("a 'queue' list on
        # the right side a column box"). Split at this top level (rather
        # than, say, only putting the queue next to the log) so the queue
        # stays visible and full-height regardless of which tab is
        # showing.
        #
        # A ttk.PanedWindow (not a plain Frame pair, which is what this
        # used to be) so the split is user-resizable by dragging the
        # divider -- per direct request, after the queue panel's own
        # "(this machine has N cores)" text was reported clipped at the
        # old fixed 260px width with no way to widen it. Starts at roughly
        # 70/30 (see the sash placement below); dragging it remembers
        # nothing across restarts (not asked for), it just re-opens at
        # that same 70/30 split every launch.
        columns = ttk.PanedWindow(self, orient="horizontal")
        self.columns = columns
        columns.pack(fill="both", expand=True)

        left = ttk.Frame(columns)
        right = ttk.Frame(columns)
        columns.add(left, weight=3)
        columns.add(right, weight=1)

        # Sets the initial divider position -- has to happen after the
        # window's real size is known (update_idletasks forces layout
        # immediately rather than waiting for the event loop), and a
        # fixed pixel guess would be wrong the moment self.geometry(...)'s
        # own "1000x840" default stops matching the actual window (a
        # maximized or manually resized one, say). in this open state, 0
        # would be reported since nothing's been laid out yet.
        self.update_idletasks()
        columns.sashpos(0, int(self.winfo_width() * 0.7))

        # The tabs above, the log below, with a draggable divider between them
        # (user, 2026-10-22: the log was too short and couldn't be resized).
        rows = ttk.PanedWindow(left, orient="vertical")
        self.left_rows = rows
        rows.pack(fill="both", expand=True)
        top = ttk.Frame(rows)
        rows.add(top, weight=3)

        nb = ttk.Notebook(top)
        self.notebook = nb
        nb.pack(fill="both", expand=True, padx=8, pady=(8, 4))

        # Prerequisites first (leftmost tab, per direct request), so it's
        # the first thing a new user sees -- Monochrome/Hybrid unchanged
        # after it.
        self.prereq_tab = PrerequisitesTab(nb, self)
        self.process_tab = ProcessTab(nb, self)
        nb.add(self.prereq_tab, text="Prerequisites")
        nb.add(self.process_tab, text="Process PDF")

        # config.ini should exist from the first launch onward, not only
        # once the person changes something -- write it now with
        # whatever's showing (hardcoded defaults, or a pre-existing
        # config.ini's own values reloaded unchanged).
        self.save_config()

        bottom = ttk.Frame(rows)
        rows.add(bottom, weight=2)

        # Add to queue / Pause / Stop are at the top of the queue panel (built here,
        # before the tabs need them).
        self._build_queue_panel(right)
        nb.bind("<<NotebookTabChanged>>", lambda _e: self._update_queue_button())
        self._update_queue_button()

        prog_row = ttk.Frame(bottom)
        # (Not shown any more: the queue panel's own bar shows the whole
        # queue's progress. Kept as objects -- older code still updates them.)
        self.progress = ttk.Progressbar(prog_row, mode="determinate")
        self.progress.pack(side="left", fill="x", expand=True, padx=(0, 8))
        self.progress_label = ttk.Label(prog_row, text="Idle", width=32, anchor="w")
        self.progress_label.pack(side="left")

        log_frame = ttk.LabelFrame(bottom, text="Log  (drag the line above to resize)")
        log_frame.pack(fill="both", expand=True, padx=8, pady=(6, 0))
        self.log_text = tk.Text(log_frame, height=8, wrap="word", state="disabled",
                                 background="#111318", foreground="#d8dee9", insertbackground="#d8dee9")
        self.log_text.pack(side="left", fill="both", expand=True)
        scroll = ttk.Scrollbar(log_frame, command=self.log_text.yview)
        scroll.pack(side="right", fill="y")
        self.log_text.configure(yscrollcommand=scroll.set)

        self.log_file_label = ttk.Label(bottom, text="Log file: (none yet)", foreground="#666666")
        self.log_file_label.pack(fill="x", padx=8, pady=(4, 8))

        # The log starts at about 40% of the window's height (was a fixed 14 lines under the
        # tabs, user 2026-10-22).
        self.update_idletasks()
        rows.sashpos(0, int(rows.winfo_height() * 0.6))

    # -- job queue panel ----------------------------------------------------
    # Statuses a row can carry, each with its own leading glyph (no image
    # icons -- a plain Unicode character sidesteps bundling/locating icon
    # files at all, and renders fine in every font this ships next to) and
    # Treeview tag (for color). "pending" is the initial state for every row
    # the moment a batch's full job list arrives, before any of them have
    # started.
    _QUEUE_GLYPH = {"pending": " ", "active": "▶", "done": "✓",
                    "failed": "✗", "deleted": "\U0001F5D1", "stopped": "⏹"}
    _QUEUE_TAG_COLOR = {"pending": "#666666", "active": "#1565c0", "done": "#2e7d32",
                         "failed": "#c62828", "deleted": "#999999", "stopped": "#999999"}

    def _build_queue_panel(self, parent):
        title = ttk.Frame(parent)
        ttk.Label(title, text="Queue", style="TLabelframe.Label").pack(side="left")
        help_icon(title, "Everything you've started with \"Queue/Start\".\n\n"
                         "A folder first shows as one line, then one line per book.\n\n"
                         "Books start in the order shown, as soon as there's room "
                         "(see \"Parallel documents\").\n\n"
                         "Double-click a finished book to open it.")
        frame = ttk.LabelFrame(parent, labelwidget=title)
        frame.pack(fill="both", expand=True, padx=(0, 8), pady=8)
        ttk.Frame(frame, height=4).pack()

        # Start / Pause / Stop at the top of the queue, in colour (user, 2026-10-22). One shared
        # set for every tab: Start submits whichever mode tab is showing (disabled on the
        # Prerequisites tab); Pause/Stop apply to everything running. tk (not ttk) buttons:
        # the Windows ttk theme ignores button colours.
        def big_button(row, text, command, bg, active, fg="#0b2540", **kw):
            return ColourButton(row, text=text, command=command, bg=bg, activebackground=active, fg=fg,
                                activeforeground=fg, disabledforeground="#8a96a3", relief="raised", bd=1,
                                font=("Segoe UI", 9, "bold"), cursor="hand2", padx=2, pady=6, **kw)
        # One row, three equal buttons: Start green, Pause blue, Stop red (user, 2026-10-22).
        # "Add / Start" (not "Add to queue / Start") so a third of the narrow column holds it.
        run_row = ttk.Frame(frame)
        run_row.pack(fill="x", padx=6, pady=(0, 8))
        run_row.columnconfigure((0, 1, 2), weight=1, uniform="run")
        self.queue_button = big_button(run_row, "Add / Start", self._on_queue_start, "#57b35c", "#459e4a",
                                       fg="white")
        self.queue_button.grid(row=0, column=0, sticky="ew", padx=(0, 3))
        self.pause_button = big_button(run_row, "Pause", self._on_pause, "#3d8fdb", "#2f7cc4", fg="white",
                                       state="disabled")
        self.pause_button.grid(row=0, column=1, sticky="ew", padx=3)
        self.stop_button = big_button(run_row, "Stop", self._on_stop, "#e04848", "#c73636", fg="white",
                                      state="disabled")
        self.stop_button.grid(row=0, column=2, sticky="ew", padx=(3, 0))

        prio_row = ttk.Frame(frame)
        prio_row.pack(fill="x", padx=6, pady=(0, 6))
        ttk.Label(prio_row, text="CPU priority:").pack(side="left")
        prio_box = ttk.Combobox(prio_row, textvariable=self.priority_var, state="readonly", width=16,
                                values=list(PRIORITY_DISPLAY.values()))
        prio_box.pack(side="left", padx=(6, 0))
        prio_box.bind("<<ComboboxSelected>>", lambda _e: self._on_priority_changed())
        help_icon(prio_row,
                  "Low (background) -- recommended: the conversion only uses computer power your "
                  "other programs don't need, so the computer stays fast for your own work.\n\n"
                  "Below normal: in between.\n\n"
                  "Normal: the conversion competes equally with your other programs. A bit faster, "
                  "but the computer can feel slow while it runs.")

        tree_row = ttk.Frame(frame)
        tree_row.pack(fill="both", expand=True, padx=6)
        self.queue_tree = ttk.Treeview(tree_row, show="tree", selectmode="extended")
        self.queue_tree.pack(side="left", fill="both", expand=True)
        for status, color in self._QUEUE_TAG_COLOR.items():
            self.queue_tree.tag_configure(status, foreground=color)
        self.queue_tree.tag_configure("active", font=("TkDefaultFont", 9, "bold"))
        qscroll = ttk.Scrollbar(tree_row, orient="vertical", command=self.queue_tree.yview)
        qscroll.pack(side="right", fill="y")
        self.queue_tree.configure(yscrollcommand=qscroll.set)
        self.queue_tree.bind("<Double-1>", self._on_queue_double_click)

        top_row = ttk.Frame(frame)
        top_row.pack(fill="x", padx=6, pady=(6, 0))
        self.move_top_btn = ttk.Button(top_row, text="Move to top", command=self._on_move_to_top)
        self.move_top_btn.pack(side="left", fill="x", expand=True)
        help_icon(top_row, "Moves the selected books up, to start right after the books running now. "
                           "They keep their order among themselves. Hold Ctrl or Shift to select "
                           "several. Books that have already started or finished stay where they are.")

        btn_row = ttk.Frame(frame)
        btn_row.pack(fill="x", padx=6, pady=(2, 2))
        self.delete_job_btn = ttk.Button(btn_row, text="Delete Job(s)", command=self._on_delete_jobs)
        self.delete_job_btn.pack(side="left", fill="x", expand=True)
        help_icon(btn_row, "Removes the selected books from the queue before they start. "
                            "Hold Ctrl or Shift to select several. Books that have already "
                            "started or finished can't be removed.")

        prog = ttk.Frame(frame)
        prog.pack(side="bottom", fill="x", padx=6, pady=(4, 8))
        self.queue_bar = ttk.Progressbar(prog, mode="determinate", maximum=1000)
        self.queue_bar.pack(fill="x")
        self.queue_progress_label = ttk.Label(prog, text="Queue empty", foreground="#444444",
                                              wraplength=260, justify="left")
        self.queue_progress_label.pack(fill="x", pady=(2, 0))
        prog.bind("<Configure>", lambda e: self.queue_progress_label.configure(wraplength=max(120, e.width - 4)))

        btn_row2 = ttk.Frame(frame)
        btn_row2.pack(fill="x", padx=6, pady=(0, 6))
        self.clear_completed_btn = ttk.Button(btn_row2, text="Clear Completed",
                                               command=self._on_clear_completed)
        self.clear_completed_btn.pack(side="left", fill="x", expand=True)
        help_icon(btn_row2, "Removes finished, failed and stopped books from the list. "
                             "Waiting and running books are left alone.")

    def priority_code(self):
        shown = self.priority_var.get()
        return next((k for k, v in PRIORITY_DISPLAY.items() if v == shown), "low")

    def reset_queue_settings(self):
        """The queue's own settings back to their defaults: one document at a time, low priority."""
        self.parallel_jobs_var.set("1")
        self.priority_var.set(PRIORITY_DISPLAY["low"])
        self._on_parallel_jobs_changed()
        self._on_priority_changed()

    def _on_priority_changed(self):
        os.environ[psp.PRIORITY_ENV] = self.priority_code()  # for processes started from now on
        self._apply_priority_to_workers()
        self.save_config()

    def _apply_priority_to_workers(self):
        """(Re)applies the chosen priority to every running worker process --
        run every couple of seconds from _poll_queue, so the setting also
        reaches processes that are already running, and any that started
        before their own startup code could lower themselves."""
        level = self.priority_code()
        for pid in descendant_pids():
            psp.set_process_priority(level, pid)

    def _on_parallel_jobs_changed(self, _event=None):
        """Clamps whatever's typed into the "Parallel documents" field
        (leaving the Spinbox's own up/down arrows to a valid range doesn't
        stop someone typing "999" directly) back into [1, core count] as
        soon as the field loses focus or Enter is pressed, then saves --
        same trigger points config.ini saving already uses for every other
        field in this GUI."""
        clamped = _clamp_parallel_jobs(self.parallel_jobs_var.get())
        self.parallel_jobs_var.set(str(clamped))
        self.save_config()

    def _clear_queue_panel(self):
        self.queue_tree.delete(*self.queue_tree.get_children())
        self.queue_jobs = []
        self.queue_item_ids = []

    def _add_placeholder_row(self, label):
        """Inserts one row for a whole not-yet-started submission (before
        it's even known how many real files it expands into) at the END of
        the queue -- new submissions always go to the back of the line.
        Returns the tree item_id, used later to find and replace this exact
        row once the real per-file list arrives."""
        item_id = self.queue_tree.insert(
            "", "end", text=f"{self._QUEUE_GLYPH['pending']} {label}", tags=("pending",))
        self.queue_jobs.append({"label": label, "status": "pending", "kind": "placeholder"})
        self.queue_item_ids.append(item_id)
        return item_id

    def _replace_placeholder_with_jobs(self, item_id, job_list):
        """Once a submission's Job has scanned its input and knows its real
        per-file list, swap that submission's single placeholder row for its
        real rows, in place -- every other row keeps its position. Returns
        the new rows' item ids, in the Job's own job_list order (its
        "queue_status" updates address rows by that local index)."""
        try:
            idx = self.queue_item_ids.index(item_id)
            self.queue_tree.delete(item_id)
            del self.queue_jobs[idx]
            del self.queue_item_ids[idx]
        except ValueError:
            idx = len(self.queue_item_ids)
        new_ids = []
        for offset, jb in enumerate(job_list):
            jb = dict(jb, status="pending", label=jb.get("display") or jb["label"])
            new_item_id = self.queue_tree.insert(
                "", idx + offset, text=f"{self._QUEUE_GLYPH['pending']} {jb['label']}", tags=("pending",))
            self.queue_jobs.insert(idx + offset, jb)
            self.queue_item_ids.insert(idx + offset, new_item_id)
            new_ids.append(new_item_id)
            if jb.get("in_path") and jb["in_path"] not in self.page_counts:
                self._count_q.put((jb.get("kind"), jb["in_path"]))
        return new_ids

    def _update_queue_status(self, idx, status):
        if idx < 0 or idx >= len(self.queue_item_ids):
            return
        self.queue_jobs[idx]["status"] = status
        glyph = self._QUEUE_GLYPH.get(status, " ")
        label = self.queue_jobs[idx]["label"]
        self.queue_tree.item(self.queue_item_ids[idx], text=f"{glyph} {label}", tags=(status,))

    def _set_item_status(self, item_id, status):
        """Status update by row id; a row that's gone (removed from the queue,
        or cleared) is silently skipped."""
        if item_id in self.queue_item_ids:
            self._update_queue_status(self.queue_item_ids.index(item_id), status)

    def _remove_row(self, item_id):
        if item_id in self.queue_item_ids:
            idx = self.queue_item_ids.index(item_id)
            self.queue_tree.delete(item_id)
            del self.queue_jobs[idx]
            del self.queue_item_ids[idx]

    def _on_queue_double_click(self, event):
        item_id = self.queue_tree.identify_row(event.y)
        if not item_id or item_id not in self.queue_item_ids:
            return
        jb = self.queue_jobs[self.queue_item_ids.index(item_id)]
        if jb.get("status") != "done":
            return  # nothing to open yet (or it failed/was skipped) -- silently ignore the click
        out_path = jb["out_path"]
        if not os.path.exists(out_path):
            messagebox.showinfo("Not found", f"Expected the output here, but it's not there:\n{out_path}")
            return
        self._open_with_os_default(out_path)

    @staticmethod
    def _open_with_os_default(path):
        """Opens `path` with whatever application the OS has associated
        with it -- the same effect as double-clicking the file in Explorer/
        Finder/a file manager. Three different mechanisms because there's
        no single cross-platform stdlib call for this: os.startfile only
        exists on Windows at all (AttributeError on other platforms, not a
        clean failure, hence checking the platform first rather than
        try/excepting our way there), while macOS and Linux each have their
        own tiny CLI launcher instead."""
        try:
            if sys.platform.startswith("win"):
                os.startfile(path)  # noqa: this attribute only exists on Windows
            elif sys.platform == "darwin":
                subprocess.Popen(["open", path])
            else:
                subprocess.Popen(["xdg-open", path])
        except Exception as e:
            messagebox.showerror("Couldn't open file", f"{path}\n\n{e}")

    def _on_move_to_top(self):
        """"Move to top" (user, 2026-11-06): the selected rows that haven't started yet go
        right after everything that has, in their order on the list. The SlotManager is
        told too, since that is what decides which book starts next; a submission still
        on its one placeholder row moves as a whole."""
        selected = set(self.queue_tree.selection())
        status = {i: jb.get("status") for i, jb in zip(self.queue_item_ids, self.queue_jobs)}
        moving = [i for i in self.queue_item_ids if i in selected and status[i] == "pending"]
        if not moving:
            if selected:
                messagebox.showinfo("Can't move", "The job(s) selected have already started or finished "
                                                  "-- only jobs still waiting their turn can be moved.")
            return
        tickets = []
        for item_id in moving:
            seq = self.queue_jobs[self.queue_item_ids.index(item_id)].get("seq")
            if seq is not None:     # an Auto book not started yet: it has no Job
                tickets.append((seq, None))
                continue
            for seq, sub in self.subs.items():
                if sub["item_id"] == item_id and sub["row_ids"] is None:
                    tickets.append((seq, None))
                    break
                if sub["row_ids"] and item_id in sub["row_ids"]:
                    tickets.append((seq, sub["row_ids"].index(item_id)))
                    break
        self.slots.move_to_front(tickets)
        rows = dict(zip(self.queue_item_ids, self.queue_jobs))
        self.queue_item_ids = ([i for i in self.queue_item_ids if status[i] != "pending"] + moving +
                               [i for i in self.queue_item_ids if status[i] == "pending" and i not in selected])
        self.queue_jobs = [rows[i] for i in self.queue_item_ids]
        for pos, item_id in enumerate(self.queue_item_ids):
            self.queue_tree.move(item_id, "", pos)
        self.queue_tree.see(moving[0])
        self._append_log(f"-- Moved {len(moving)} job(s) to the top of the queue. --")

    def _on_delete_jobs(self):
        """Removes the selected rows that haven't started yet from the queue
        -- completely, not just marked. A document row is skipped by its
        submission's Job (its in_path goes into that submission's deleted
        set); a submission that hasn't expanded into files yet (still one
        placeholder row) is cancelled as a whole."""
        selected = self.queue_tree.selection()
        if not selected:
            return
        removed, blocked = 0, 0
        for item_id in selected:
            if item_id not in self.queue_item_ids:
                continue
            jb = self.queue_jobs[self.queue_item_ids.index(item_id)]
            if jb.get("status") != "pending":
                blocked += 1
                continue
            if jb.get("auto_held"):
                jb["auto_held"] = False
                self.slots.withdraw(jb["seq"])
                self.process_tab.cancel_check(item_id)
            for sub in self.subs.values():
                if sub["item_id"] == item_id and sub["row_ids"] is None:
                    sub["cancel"].set()
                    break
                if sub["row_ids"] and item_id in sub["row_ids"]:
                    sub["deleted"].add(jb["in_path"])
                    break
            self._remove_row(item_id)
            removed += 1
        if blocked and not removed:
            messagebox.showinfo(
                "Can't delete", "The job(s) selected have already started, finished, or otherwise "
                                "settled -- only jobs still waiting their turn can be removed from "
                                "the queue this way.")
        elif removed:
            note = (f"; {blocked} selected job(s) had already started or finished and were left alone"
                    if blocked else "")
            self._append_log(f"-- Removed {removed} queued job(s) from the queue{note}. --")
            self._idle_if_finished()

    def _on_clear_completed(self):
        """"Clear Completed" -- removes every settled row (done/failed/
        stopped) from the queue panel. Never touches a waiting or running
        row. Rows are tracked by id per submission (see _set_item_status),
        so settled rows can be cleared at any time, even from a submission
        that's still running."""
        settled = [item_id for jb, item_id in zip(self.queue_jobs, self.queue_item_ids)
                   if jb.get("status") in ("done", "failed", "deleted", "stopped")]
        for item_id in settled:
            self._remove_row(item_id)
        if settled:
            self._append_log(f"-- Cleared {len(settled)} completed job(s) from the queue. --")

    def save_config(self):
        """Writes the CURRENT state of both tabs to config.ini, whichever
        one triggered the change -- every field lives in one of the two
        tabs, so a full rewrite is simplest and keeps the file always
        consistent with what's on screen, at the cost of no real
        downside (it's a tiny text file)."""
        process_tab = getattr(self, "process_tab", None)
        if process_tab is None:
            return  # still under construction; nothing to save yet
        parser = configparser.ConfigParser()
        parser["process"] = process_tab.get_config_dict()
        parser["queue"] = {"parallel_jobs": str(_clamp_parallel_jobs(self.parallel_jobs_var.get())),
                           "priority": self.priority_code()}
        try:
            with open(CONFIG_PATH, "w", encoding="utf-8") as f:
                parser.write(f)
        except OSError:
            pass  # non-fatal -- the GUI just won't remember settings this run

    # -- job control ----------------------------------------------------
    # Default width: widened step by step while each extra line of options
    # it saves (across all groups on both mode tabs) costs at most this
    # much extra width, measured in widths of the default UI font's "0" so
    # it follows Windows display scaling. On the user's display (10px "0")
    # this lands at ~1900px -- the layout they picked by hand -- where the
    # previous steps saved a line per 10-160px and the next would cost
    # ~340px for a single line.
    MAX_WIDTH_PER_LINE_SAVED_IN_DIGITS = 20
    QUEUE_PANEL_FRAC = 0.3

    def _fit_default_geometry(self):
        """Opens the window at the smallest size that shows every option
        in every tab without scrolling: the reference width above, and
        exactly the height the tallest mode tab's options need at that
        width (measured, since the flowing option rows wrap differently
        at different widths) -- both capped to the screen's usable area
        (minus the taskbar), in which case the options pane scrolls as
        before. Centered in that area.

        The window stays mapped but fully transparent while measuring
        (a withdrawn window doesn't lay out its contents, so it can't be
        measured), so the tab switching and resizing below aren't seen."""
        try:
            self.attributes("-alpha", 0.0)
        except tk.TclError:
            pass
        try:
            self._fit_default_geometry_inner()
        finally:
            try:
                self.attributes("-alpha", 1.0)
            except tk.TclError:
                pass

    def _flow_groups(self):
        def walk(w):
            yield w
            for c in w.winfo_children():
                yield from walk(c)
        return [w for tab in (self.process_tab,) for w in walk(tab.content)
                if isinstance(w, FlowGroup)]

    def _pick_default_width(self, digit, max_w):
        """Narrowest-to-widest walk over the widths where some option line
        stops wrapping: keep widening while each line saved costs at most
        MAX_WIDTH_PER_LINE_SAVED_IN_DIGITS, stop at the first step that
        costs more (height is fitted separately afterwards). Simulated with
        FlowGroup.lines_at, so nothing visibly resizes while it searches."""
        groups = self._flow_groups()
        if not groups:
            return min(172 * digit, max_w)
        left = 1 - self.QUEUE_PANEL_FRAC
        # Options-row width = divider position - fixed margins, measured with
        # a mode tab showing (groups on a hidden tab never get a real width).
        shown = self.notebook.select()
        self.notebook.select(self.process_tab)
        self.columns.sashpos(0, int(self.winfo_width() * left))
        ref = next(g for g in groups if g.box.master is self.process_tab.content)
        prev_w = None
        for _ in range(10):  # the options area gets its real width a few event cycles later
            self.update()
            if ref.winfo_width() == prev_w and prev_w > 1:
                break
            prev_w = ref.winfo_width()
        margin = self.columns.sashpos(0) - ref.winfo_width()
        self.notebook.select(shown)

        def total_lines(w):
            return sum(g.lines_at(w * left - margin) for g in groups)

        start = max(self.minsize()[0], 60 * digit)
        step = max(2, digit)
        breaks, prev = [], None
        for g in groups:
            g.hold_sizes(True)
        try:
            for w in range(start, max(start, max_w) + 1, step):
                n = total_lines(w)
                if n != prev:
                    breaks.append((w, n))
                    prev = n
        finally:
            for g in groups:
                g.hold_sizes(False)
        if not breaks:
            return min(start, max_w)
        budget = self.MAX_WIDTH_PER_LINE_SAVED_IN_DIGITS * digit
        width, lines = breaks[0]
        for w, n in breaks[1:]:
            if (w - width) / max(1, lines - n) <= budget:
                width, lines = w, n
            else:
                break
        return int(min(max_w, width + step))  # a little slack past the breakpoint

    def _fit_default_geometry_inner(self):
        self.update()
        chrome_w = self.winfo_rootx() - self.winfo_x()
        chrome_h = self.winfo_rooty() - self.winfo_y()
        work_x, work_y, work_w, work_h = _screen_work_area(self)
        max_w = work_w - 2 * chrome_w
        max_h = work_h - chrome_h - chrome_w
        digit = tkfont.nametofont("TkDefaultFont").measure("0")
        width = self._pick_default_width(digit, max_w)
        self.geometry(f"{width}x{self.winfo_height()}")
        self.update()
        self.columns.sashpos(0, int(width * (1 - self.QUEUE_PANEL_FRAC)))

        def extra_height_needed():
            shown = self.notebook.select()
            extra = None
            for tab in (self.process_tab,):
                self.notebook.select(tab)
                # The flowing option rows re-wrap one event cycle after a
                # width change, which changes the content height again --
                # measure until it stops changing.
                need, prev = None, object()
                for _ in range(8):
                    self.update()
                    need = tab.content.winfo_reqheight() - tab.scroll_canvas.winfo_height()
                    if need == prev:
                        break
                    prev = need
                extra = need if extra is None else max(extra, need)
            self.notebook.select(shown)
            return extra

        # Repeated, not one-shot: growing the window doesn't hand all the
        # new height to the options pane when the log panel below it was
        # squeezed under its own natural height at the starting size --
        # the log takes its share back first.
        x = work_x + max(0, (work_w - width - 2 * chrome_w) // 2)
        height = self.winfo_height()
        for _ in range(4):
            extra = extra_height_needed()
            new_height = min(max(height + extra, 560), max_h)
            if new_height == height:
                break
            height = new_height
            self.geometry(f"{width}x{height}")
        # the window opens at 80% of the usable screen in both directions, centred; the options
        # pane scrolls when they do not all fit (the measured size above is only a starting point)
        width = max(860, min(max_w, int(work_w * 0.8)))
        height = max(560, min(max_h, int(work_h * 0.8)))
        x = work_x + max(0, (work_w - width - 2 * chrome_w) // 2)
        y = work_y + max(0, (work_h - height - chrome_h - chrome_w) // 2)
        self.geometry(f"{width}x{height}+{x}+{y}")
        self.update()      # the new width has to be in force before the divider is placed
        self.columns.sashpos(0, int(self.winfo_width() * (1 - self.QUEUE_PANEL_FRAC)))

    def _current_mode_tab(self):
        tab = self.nametowidget(self.notebook.select())
        return tab if isinstance(tab, ProcessTab) else None

    def _update_queue_button(self):
        self.queue_button.configure(state="normal" if self._current_mode_tab() else "disabled")

    def _on_queue_start(self):
        tab = self._current_mode_tab()
        if tab is not None:
            tab._on_run()

    def enqueue_job(self, params, run_button):
        """"Queue/Start" -- adds a submission and starts it right away: its
        documents then wait for free slots in the shared SlotManager, in
        queue order, alongside every other running submission's."""
        if getattr(self, "prereq_tab", None) is not None and self.prereq_tab._busy:
            messagebox.showwarning("Busy", "A prerequisite check/install is currently running "
                                    "-- wait for it to finish first.")
            return
        label = queue_display_name(params["input_path"])
        label = f"{label} ({params.get('mode_label', params['mode'])})"
        item_id = self._add_placeholder_row(label)
        if self.subs:
            self._append_log(f"-- Added to queue: {label} (starts as soon as a slot is free) --")
        self._start_submission(dict(params=params, run_button=run_button, label=label, item_id=item_id))

    def is_running(self):
        return bool(self.subs) or any(jb.get("auto_held") for jb in self.queue_jobs)

    def _new_run_screen(self):
        self._clear_log()
        self.progress.configure(value=0, maximum=1)
        self.progress_label.configure(text="Starting...")

    def add_auto_books(self, books):
        """The Auto tab's books join the queue at once, in line like any other: a row each, its
        place kept by a reserved ticket, no Job yet -- a Job is a thread and a log file, so 300
        books don't get one until each is looked at, near its turn (ProcessTab.tick). Returns how
        many were new."""
        have = {os.path.normcase(os.path.abspath(jb["in_path"])) for jb in self.queue_jobs
                if jb.get("in_path") and jb.get("status") in ("pending", "active")}
        new = [b for b in books if os.path.normcase(os.path.abspath(b["in_path"])) not in have]
        if not new:
            return 0
        if not self.is_running():
            self._new_run_screen()
        self._queue_open = True
        for b in new:
            self._submission_seq += 1
            self.slots.reserve(self._submission_seq)
            jb = dict(b, label=b["display"], status="pending", seq=self._submission_seq, auto_held=True)
            item_id = self.queue_tree.insert(
                "", "end", text=f"{self._QUEUE_GLYPH['pending']} {jb['label']}", tags=("pending",))
            self.queue_jobs.append(jb)
            self.queue_item_ids.append(item_id)
            if jb["in_path"] not in self.page_counts:
                self._count_q.put((jb["kind"], jb["in_path"]))
        self.pause_button.configure(state="normal", text="Resume" if self.paused else "Pause")
        self.stop_button.configure(state="normal")
        self._append_log(f"-- Auto: {len(new)} book(s) added to the queue; each is looked at shortly "
                         f"before its turn --")
        return len(new)

    def start_auto_book(self, item_id, jb, params):
        """A looked-at Auto book gets its Job, in its reserved place in line."""
        jb["auto_held"] = False
        self._set_item_status(item_id, "pending")   # takes off "(checking...)"
        self._start_submission(dict(params=params, run_button=self.queue_button, item_id=item_id, seq=jb["seq"],
                                    label=f"{jb['label']} ({params.get('mode_label', params['mode'])})"))

    def settle_auto_book(self, item_id, jb, status):
        jb["auto_held"] = False
        self.slots.withdraw(jb["seq"])
        self._set_item_status(item_id, status)
        self._idle_if_finished()

    def _stop_auto_books(self):
        """Stop: Auto books not started yet show as stopped, and the look at them ends."""
        for item_id, jb in list(zip(self.queue_item_ids, self.queue_jobs)):
            if jb.get("auto_held"):
                jb["auto_held"] = False
                self.slots.withdraw(jb["seq"])
                self._set_item_status(item_id, "stopped")
        self.process_tab.cancel_check()

    def _idle_if_finished(self):
        if not self.is_running():
            # Said once per run of the queue, and only here: nothing running, nothing waiting.
            if getattr(self, "_queue_open", False):
                self._queue_open = False
                waiting = sum(1 for jb in self.queue_jobs if jb.get("status") in ("pending", "active"))
                if getattr(self, "_queue_stopped", False):
                    self._append_log("\n=== Queue stopped ===")
                elif not waiting:
                    failed = sum(1 for jb in self.queue_jobs if jb.get("status") == "failed")
                    self._append_log("\n=== All jobs finished ===" if not failed else
                                     f"\n=== All jobs finished ({failed} failed -- see above) ===")
                self._queue_stopped = False
            self.paused = False
            self.pause_button.configure(state="disabled", text="Pause")
            self.stop_button.configure(state="disabled")
            self.progress_label.configure(text="Done")

    def _start_submission(self, entry):
        seq = entry.get("seq")
        if seq is None:
            if not self.is_running():
                self._new_run_screen()
            self._submission_seq += 1
            seq = self._submission_seq
        self.active_run_button = entry["run_button"]
        self._queue_open = True      # the queue has work: "All jobs finished" is owed when it empties
        control = psp.JobControl()
        if self.paused:
            control.pause()
        sub = dict(seq=seq, label=entry["label"], item_id=entry["item_id"], row_ids=None,
                   input_path=entry["params"].get("input_path"),
                   control=control, deleted=set(), cancel=threading.Event(), progress=(0, 0, ""))
        self.subs[seq] = sub
        self.pause_button.configure(state="normal", text="Resume" if self.paused else "Pause")
        self.stop_button.configure(state="normal")
        self.slots.set_capacity(_clamp_parallel_jobs(self.parallel_jobs_var.get()))
        job = Job(entry["params"], emit=lambda kind, payload, seq=seq: self.q.put((kind, payload, seq)),
                  job_control=control, deleted_paths=sub["deleted"],
                  parallel_jobs=self.slots.capacity, slots=self.slots, seq=seq, cancel_event=sub["cancel"])
        sub["job"] = job
        sub["thread"] = threading.Thread(target=job.run, daemon=True)
        sub["thread"].start()

    def _on_pause(self):
        if not self.is_running():
            return
        self.paused = not self.paused
        # Order matters: the pause/stop signals are shared with the workers
        # and have a lock inside -- signal while everyone is running, and
        # unfreeze before signalling again, so the app never waits on a lock
        # a frozen worker happens to hold.
        if not self.paused:
            self._unfreeze_workers()
        for sub in self.subs.values():
            if self.paused:
                sub["control"].pause()
            else:
                sub["control"].resume()
        if self.paused:
            self._freeze_workers()
            self.pause_button.configure(text="Resume")
            self._append_log("-- Paused: all work is frozen where it is (no CPU used) until Resume --")
            self.progress_label.configure(text="Paused")
        else:
            self.pause_button.configure(text="Pause")
            self._append_log("-- Resumed --")
            self.progress_label.configure(text="Resuming...")

    def _on_window_close(self):
        """Closing the window ends the app and all its work at once. It used to only close the
        window: Python then waited for the books' processes to reach a stop check, so the app ran
        on unseen for minutes (user, 2026-10-24). Books still running are abandoned like Stop
        immediately; settings are already saved as they change."""
        import signal
        busy = self.is_running()
        if busy and not messagebox.askyesno(
                "Close the app?",
                "Books are still being processed or analysed.\n\nClose anyway? The books in progress are "
                "abandoned (nothing is written for them), as with Stop immediately.", parent=self):
            return
        self._unfreeze_workers()
        for sub in self.subs.values():
            sub["control"].request_stop()
        for pid in descendant_pids():
            try:
                os.kill(pid, signal.SIGTERM)    # TerminateProcess on Windows
            except OSError:
                pass
        if busy:
            # an output a book was saving when it was ended is incomplete
            for sub in self.subs.values():
                job = sub.get("job")
                for out, t0 in list(getattr(job, "running", {}).items()) if job else []:
                    remove_unfinished_output(out, t0)
        self.destroy()
        if busy:
            os._exit(0)

    def _freeze_workers(self):
        """Pause: freezes every worker process of the app (books, their page
        workers, and the jbig2/tesseract runs they started), wherever each
        one is -- the per-page pause alone let books in their final steps
        (text compression, OCR) keep running at full speed. Also called
        every ~2 s while paused, for anything started just as Pause was
        clicked."""
        for pid in self._queue_worker_pids():
            if pid not in self._frozen_pids and set_process_frozen(pid, True):
                self._frozen_pids.add(pid)

    def _queue_worker_pids(self):
        """The queue's worker processes and everything they started (page
        workers, jbig2, tesseract)."""
        pids = []
        for sub in self.subs.values():
            executor = getattr(sub.get("job"), "executor", None)
            for proc in list(getattr(executor, "_processes", {}).values()) if executor else []:
                if proc.pid:
                    pids.append(proc.pid)
                    pids.extend(descendant_pids(proc.pid))
        # ...and every other process the app started: the Auto planner's
        # page checkers kept running (and starting) through Pause, so the
        # computer never got its rest (2026-10-11)
        if self.paused:
            pids.extend(p for p in descendant_pids() if p not in pids)
        return pids

    def _end_helper_processes(self):
        """Stop immediately: ends the books' processes and everything they
        started -- page workers, jbig2 and tesseract runs. A book's process
        sees the stop request only between pages and steps, so a book in its
        whole-book steps (content boxes, crop, padding) went on for minutes
        after Stop: New Masses no.9 for 8 minutes, until its text encoding
        started (user, 2026-10-24). Each ended book reports "stopped", and
        Job removes the output it may have half written."""
        import signal
        for sub in self.subs.values():
            executor = getattr(sub.get("job"), "executor", None)
            for proc in list(getattr(executor, "_processes", {}).values()) if executor else []:
                for pid in (descendant_pids(proc.pid) + [proc.pid]) if proc.pid else []:
                    try:
                        os.kill(pid, signal.SIGTERM)    # TerminateProcess on Windows
                    except OSError:
                        pass

    def _unfreeze_workers(self):
        for pid in list(self._frozen_pids):
            set_process_frozen(pid, False)
        self._frozen_pids.clear()

    def _on_stop(self):
        if not self.subs:
            # only Auto's look at the books is going on: stop it, nothing to ask
            if self.is_running():
                self._unfreeze_workers()
                self._stop_auto_books()
                self._queue_stopped = True
                self._idle_if_finished()
                self._append_log("-- Stop: analysis of the books stopped. --")
            return
        # A batch (a folder with more than one book/PDF/DjVu inside it) can
        # run for a long time, and "Stop" used to always mean "abandon
        # whatever's in flight right now" -- discarding a book that was
        # 95% done along with it. Asking which kind of stop is wanted, per
        # direct request, so a book already most of the way through never
        # has to be reprocessed from scratch just because Stop was clicked
        # a minute early.
        choice = ask_three_way(
            self, "Stop job?",
            "How do you want to stop?\n\n"
            "This applies to everything in the queue.\n\n"
            "• Stop after current book: lets the book(s) being processed right now finish and "
            "save normally, then stops before starting any other. Nothing still waiting in the "
            "queue will be touched.\n\n"
            "• Stop immediately: abandons the book(s) being processed right now -- nothing is "
            "written for them, so you'll need to rerun them later. Books that had already "
            "finished are unaffected either way.",
            choices=[
                ("after_current", "Stop after current book", True),
                ("immediate", "Stop immediately", False),
                (None, "Cancel", False),
            ])
        if choice is None:
            return
        # Either way, no Auto book starts that hasn't yet.
        self._queue_stopped = True       # the queue then ends with "Queue stopped", not "All jobs finished"
        self._stop_auto_books()
        # Frozen workers can neither finish nor notice a stop request.
        self._unfreeze_workers()
        if self.paused:
            self.paused = False
            for sub in self.subs.values():
                sub["control"].resume()
            self.pause_button.configure(text="Pause")
        if choice == "after_current":
            for sub in self.subs.values():
                sub["control"].request_stop_after_current()
            self.stop_button.configure(state="disabled")  # avoid piling up repeat clicks
            self._append_log("-- Stop requested: will finish the book currently in progress, "
                              "then stop before starting the next one. --")
            self.progress_label.configure(text="Stopping after this book...")
        else:
            for sub in self.subs.values():
                sub["control"].request_stop()
            self._end_helper_processes()
            self.stop_button.configure(state="disabled")  # avoid piling up repeat clicks
            self.pause_button.configure(state="disabled")
            self._append_log("-- Stop requested -- finishing up... --")
            self.progress_label.configure(text="Stopping...")

    def _poll_queue(self):
        self.slots.set_capacity(_clamp_parallel_jobs(self.parallel_jobs_var.get()))
        self._priority_tick += 1
        if self._priority_tick % 10 == 0:  # every ~1 s
            self._update_queue_progress()
        if self._priority_tick % 20 == 0:  # every ~2 s
            self._apply_priority_to_workers()
            if self.paused and self.is_running():
                self._freeze_workers()
        try:
            while True:
                kind, payload, *rest = self.q.get_nowait()
                sub = self.subs.get(rest[0]) if rest else None
                if kind == "log":
                    self._append_log(payload)
                elif kind == "live_progress":
                    self._append_log(payload, overwrite_last=True)
                elif kind == "progress":
                    if sub is not None:
                        sub["progress"] = payload
                    self._show_progress(payload[2])
                elif kind == "logfile":
                    self.log_file_path = payload
                    self.log_file_label.configure(text=f"Log file: {payload}")
                elif kind == "done":
                    sub = self.subs.pop(rest[0], None) if rest else None
                    if rest:
                        self.slots.withdraw(rest[0])   # an Auto book's reserved place, if it never offered a book
                    if sub is not None and sub["row_ids"] is None:
                        # Never expanded into files: cancelled (placeholder already
                        # removed), or nothing found / couldn't start (see the log).
                        self._set_item_status(sub["item_id"], "failed")
                    elif sub is not None:
                        # Documents that never got to start (Stop was pressed) --
                        # show them as stopped rather than waiting forever.
                        for item_id in sub["row_ids"]:
                            if item_id in self.queue_item_ids and                                     self.queue_jobs[self.queue_item_ids.index(item_id)]["status"] == "pending":
                                self._set_item_status(item_id, "stopped")
                    if self.is_running():
                        self._show_progress("")
                    else:
                        self._idle_if_finished()
                elif kind == "auto_checked":
                    self.process_tab.check_finished(*payload)
                elif kind == "prereq_status":
                    key, ok = payload
                    self.prereq_tab._set_status(key, ok)
                elif kind == "prereq_done":
                    self.prereq_tab._set_busy(False)
                elif kind == "doc_progress":
                    self.doc_fraction[payload[0]] = payload[1]
                elif kind == "queue_list":
                    if sub is not None and not sub["cancel"].is_set():
                        sub["row_ids"] = self._replace_placeholder_with_jobs(sub["item_id"], payload)
                elif kind == "queue_status":
                    idx, status = payload
                    if sub is not None and sub["row_ids"] and 0 <= idx < len(sub["row_ids"]):
                        self._set_item_status(sub["row_ids"][idx], status)
        except queue.Empty:
            pass
        self.process_tab.tick()
        self.after(100, self._poll_queue)

    def _page_count_worker(self):
        while True:
            kind, path = self._count_q.get()
            if path not in self.page_counts:
                self.page_counts[path] = count_book_pages(kind, path)

    def _book_weight(self, jb):
        """A book's share of the queue's work, in pages."""
        pages = self.page_counts.get(jb.get("in_path"))
        if not pages:
            known = [v for v in self.page_counts.values() if v]
            pages = float(statistics.median(known)) if known else 250.0
        return pages * (0.02 if jb.get("kind") == "optimize" else 1.0)   # a lossless optimize takes seconds

    def _update_queue_progress(self):
        """The bar at the bottom of the queue panel: share of the queue's pages
        done, and a rough time left from the pace of the last few minutes."""
        total = done = 0.0
        waiting = running = 0
        for jb in self.queue_jobs:
            st = jb.get("status")
            if jb.get("kind") == "placeholder" or st not in ("pending", "active", "done", "failed"):
                continue
            w = self._book_weight(jb)
            total += w
            if st in ("done", "failed"):
                done += w
            elif st == "active":
                running += 1
                done += w * self.doc_fraction.get(jb.get("in_path"), 0.0)
            else:
                waiting += 1
        total += self._cleared_pages
        done += self._cleared_pages
        if total <= 0 or (not running and not waiting):
            if not self.is_running():
                self._rate_samples = []
                self._cleared_pages = 0.0
            self.queue_bar.configure(value=1000 if total > 0 else 0)
            self.queue_progress_label.configure(text="Queue finished" if total > 0 else "Queue empty")
            return
        frac = done / total
        self.queue_bar.configure(value=int(frac * 1000))
        text = f"{frac:.0%} of the queue done -- {running} book(s) running, {waiting} waiting"
        now = time.time()
        if self.paused:
            self._rate_samples = []
            text += " (paused)"
        else:
            self._rate_samples.append((now, done))
            self._rate_samples = [(t, d) for t, d in self._rate_samples if now - t <= 900]
            t0, d0 = self._rate_samples[0]
            if now - t0 >= 120 and done > d0:
                rate = (done - d0) / (now - t0)
                text += f"\n{format_duration((total - done) / rate)} left (rough estimate)"
            else:
                text += "\n(time left: estimating...)"
        self.queue_progress_label.configure(text=text)

    def _show_progress(self, label):
        """One progress bar for everything running: documents finished out of
        documents found, summed over the running submissions."""
        done = sum(s["progress"][0] for s in self.subs.values())
        total = sum(s["progress"][1] for s in self.subs.values())
        if total:
            self.progress.configure(value=done, maximum=total)
            running = f" ({len(self.subs)} submissions)" if len(self.subs) > 1 else ""
            self.progress_label.configure(text=f"{done}/{total}{running}: {label}"[:40])

    def _clear_log(self):
        self.log_text.configure(state="normal")
        self.log_text.delete("1.0", "end")
        self.log_text.configure(state="disabled")
        self._last_line_was_progress = False

    def _append_log(self, msg, overwrite_last=False):
        self.log_text.configure(state="normal")
        # Live per-page progress (e.g. "jbig2: page 40/362...") overwrites
        # its own previous line instead of appending hundreds of near-
        # identical ones -- but only when the PREVIOUS line was also a
        # live-progress update; a real log line landing in between (a new
        # "encoding N pages..." message, say) must still appear as its
        # own line, not get eaten by the next progress update thinking
        # it's still overwriting the same spot.
        if overwrite_last and getattr(self, "_last_line_was_progress", False):
            self.log_text.delete("end-2l", "end-1l")
        self.log_text.insert("end", msg + "\n")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")
        self._last_line_was_progress = overwrite_last


def _hide_own_console():
    """Hide the black console window that Windows opens when the .py file is double-clicked (py.exe
    -> python.exe). Only done when the app was started from Explorer -- the parent chain is py.exe /
    python.exe and then explorer.exe -- so a terminal the user typed the command into stays visible."""
    if os.name != "nt" or multiprocessing.current_process().name != "MainProcess":
        return
    try:
        import ctypes
        import psutil
        p = psutil.Process().parent()
        while p is not None and p.name().lower() in ("py.exe", "pyw.exe", "python.exe", "pythonw.exe"):
            p = p.parent()
        if p is None or p.name().lower() != "explorer.exe":
            return
        hwnd = ctypes.windll.kernel32.GetConsoleWindow()
        if hwnd:
            ctypes.windll.user32.ShowWindow(hwnd, 0)       # SW_HIDE
    except Exception:
        pass


if __name__ == "__main__":
    # Required for the parallel job queue (ProcessPoolExecutor) to work
    # correctly once this script is packaged into a frozen Windows .exe
    # (e.g. via PyInstaller) -- without it, a frozen exe that spawns worker
    # processes can end up relaunching the whole GUI in each one instead of
    # just running the worker function. A complete no-op on Linux/Mac and
    # on an unfrozen Windows run, so safe to always call.
    multiprocessing.freeze_support()
    _hide_own_console()
    App().mainloop()
