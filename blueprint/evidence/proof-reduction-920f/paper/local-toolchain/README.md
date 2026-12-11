# Isolated original-font TeX fallback

This setup writes only to `/tmp/920f-local-tex`, `/tmp/920f-texmf` and `/tmp/920f-local-paper-output`. It does not modify system TeX configuration or repository files. The original source is passed to pdfLaTeX unchanged.

## Result

The source `/tmp/jain-920f-repo/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA-256 `09072db9bb56b7d658881c006594a5cbea6320af546684db512a675683bb7ee7`, compiled successfully three times. The final PDF has 65 pages and 584069 bytes. The last pass has no undefined references or citations, no font warnings, no missing characters and no overfull boxes. It reports three underfull boxes and 22 margin-note movement warnings. All 19 fonts in the resulting PDF are embedded Type 1 fonts with Unicode maps.

The manuscript continues to select kpfonts for text and newpxmath for mathematics. No font-family substitutions were made. Automatic bitmap/font/format generation is disabled in the build environment.

## Why the standard command initially failed

The host provides pdfLaTeX and most TeX packages, but its filename databases/configuration links point at a missing `/var/lib/texmf`. The default database-only search therefore fails to find even installed `latex.ltx`. The process-local `TEXMF` list permits direct discovery of the installed distribution. A task-local format and task-local `pdftex.map` supply the missing generated files.

The additional official CTAN bundles are kpfonts, newpx, newtx (a declared newpx dependency), thmtools and kastrup/binhex. Versions and exact archive hashes are recorded in `/tmp/920f-local-paper-output/tex-environment.json`. No distribution-wide package installation was performed.

## Reproduce the setup and standalone build

Keep `bootstrap_local.py` and `build_local.py` together. With the same installed base TeX distribution:

```bash
python /tmp/920f-local-tex/bootstrap_local.py
python /tmp/920f-local-tex/build_local.py
```

The bootstrap checks exact SHA-256 values before using any archive. If an official upstream archive changes, it stops rather than silently accepting different font files. The retrieved archives are retained beside these scripts. The bootstrap compiles the original docstrip installers for thmtools and binhex, constructs the local format if absent, and installs the unchanged files in the local TeX tree.

## Use the same environment for the project paper builder

The project paper agent owns repository PDF/reference/evidence writes. It can reuse this environment without changing the manuscript or project builder:

```python
import os
import runpy
import sys

sys.path.insert(0, "/tmp/920f-local-tex")
import build_local

os.environ.update(build_local.environment())
# Set sys.argv to the project's required arguments before run_path, if any.
runpy.run_path(
    "/tmp/jain-920f-repo/blueprint/evidence/proof-reduction-920f/build_paper.py",
    run_name="__main__",
)
```

The inherited `TEXMFOUTPUT` is only a fallback: an explicit pdfLaTeX `-output-directory` in the project builder still selects its own output directory.

## Receipts

The output directory contains `build-receipt.json` (exact source and PDF hashes, command lines and exit codes), `tex-environment.json` (engine, packages, versions, archive hashes, environment and configuration hashes), `loaded-input-manifest.json` (214 loaded files and their SHA-256 values), `pdffonts.txt`, all three pass logs, the local format build log, and the standalone PDF/auxiliary files. The project paper build should produce its own baseline/new receipts using this same environment.
