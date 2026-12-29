Bundled command-line tools (Windows, 64-bit)
============================================

The program puts this folder (and jbig2\) at the front of PATH when it starts,
so it uses these copies and needs nothing installed. Assembled 2026-12-10.
Each program comes with only the DLLs it loads.

Tool                    Version   Source (package, sha256-checked on download)
----------------------  --------  ---------------------------------------------------------
tesseract.exe           5.5.5     MSYS2 ucrt64: mingw-w64-ucrt-x86_64-tesseract-ocr 5.5.5-1
jbig2dec.exe            0.20      MSYS2 ucrt64: mingw-w64-ucrt-x86_64-jbig2dec 0.20-1
ddjvu.exe, djvused.exe  3.5.30    MSYS2 ucrt64: mingw-w64-ucrt-x86_64-djvulibre 3.5.30-2
jbig2\jbig2.exe         0.32      conda-forge win-64: jbig2enc 0.32 (h477610d_0), with
                                  leptonica 1.87.0 and the MSVC runtime from conda-forge

tessdata\*.traineddata  eng, osd, fra, deu, rus, heb from github.com/tesseract-ocr/tessdata_fast.
                        Other languages are downloaded into tessdata\ when a book needs them.
tessdata\configs, tessconfigs   from the MSYS2 tesseract-ocr package; pdf.ttf from Tesseract.

Licenses: LICENSES\ holds the license of every package these files come from
(Tesseract, jbig2enc, leptonica: Apache/BSD-style; jbig2dec: AGPL-3.0;
DjVuLibre: GPL-2.0; the rest as listed in each folder).

Source code for the exact versions:
  MSYS2 packages:  https://repo.msys2.org/mingw/sources/  (build recipes:
                   https://github.com/msys2/MINGW-packages)
  conda-forge:     https://github.com/conda-forge/jbig2enc-feedstock and the
                   leptonica-feedstock, plus the upstream projects:
                   https://github.com/agl/jbig2enc, https://github.com/DanBloomberg/leptonica
  Upstream:        https://github.com/tesseract-ocr/tesseract,
                   https://github.com/ArtifexSoftware/jbig2dec,
                   https://sourceforge.net/projects/djvu/

To update a tool: replace its .exe and DLLs here with a newer build from the same source.
