# Scan processor

Turns scanned books (PDFs, folders of page images, DjVu) into small, searchable PDFs: text becomes crisp
black-and-white JBIG2 with a new OCR layer; pictures can be kept in grey or colour. Pages are cropped to their
content and given one page size, never scaled; page numbers are kept and pages set flush to them.

## Tabs

- **Monochrome**: every page becomes black-and-white text (pictures too).
- **Hybrid**: pictures kept in grey or colour, text drawn on top in black and white.
- **Auto**: looks at each book in a folder and picks Mono or Hybrid itself (and whether to split two-page scans).

How each one decides: see the descriptions in the program's tabs.

## Running it

1. Install Python 3.10 or later.
2. Keep the layout as it is: `process_scanned_pdf_gui.py` in one folder, and the `Main_App_files` folder
   (everything else, this file included) beside it. The window file looks for the rest in `Main_App_files`.
3. Start it: `python process_scanned_pdf_gui.py` (or double-click the file on Windows).
4. Open the **Prerequisites** tab: it checks for, and can install, what's missing.

What it needs:

- Python packages: opencv-python, numpy, pikepdf, Pillow, scikit-image, PyMuPDF, pytesseract
  (and psutil, optional, for Pause and CPU priority):
  `python -m pip install opencv-python numpy pikepdf Pillow scikit-image PyMuPDF pytesseract psutil`
- On Windows, nothing else: the command-line tools (JBIG2 encoder and decoder, DjVuLibre, Tesseract OCR with
  English, French, German, Russian and Hebrew) come with the program, in `Main_App_files\bin` -- see the
  README there for where each came from. Other OCR languages download by themselves when a book needs them.
- On Linux/Mac: Tesseract OCR, jbig2enc, jbig2dec and (for DjVu files only) DjVuLibre, from apt/brew;
  the Prerequisites tab installs them.

## Files

| File | What it is |
|---|---|
| `process_scanned_pdf_gui.py` | the program (window, queue, the three tabs) |
| `process_scanned_pdf.py` | the conversion itself (also runs on its own in a terminal) |
| `book_classifier.py` | the Auto tab's look at each book |
| `hybrid_advisor.py`, `text_advisor.py` | the "Analyze & recommend" suggestions |
| `margin_clean.py` | the final clean-up of scan junk in the margins |
| `bin\` | the bundled Windows tools (jbig2, jbig2dec, ddjvu/djvused, Tesseract and its language files) |
| `config.ini` | your own settings, written by the program -- **don't share it**; a new user gets the defaults |
