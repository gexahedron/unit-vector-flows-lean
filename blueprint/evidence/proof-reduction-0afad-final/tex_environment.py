#!/usr/bin/env python3
"""Reuse the documented, hash-pinned local pdfLaTeX recovery for this build.

No system TeX configuration or previous evidence is modified. The shared
recovery scripts verify every downloaded CTAN archive before installation.
Only this contribution's evidence and its task-specific temporary tree change.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
SHARED = ROOT / "blueprint/evidence/proof-reduction-920f/paper/local-toolchain"

def load(name, path):
    specification = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(specification)
    sys.modules[name] = module
    specification.loader.exec_module(module)
    return module

build = load("build_local", SHARED / "build_local.py")
build.BASE = Path("/tmp/proof-0afad-local-tex")
build.TREE = Path("/tmp/proof-0afad-texmf")
build.OUT = Path("/tmp/proof-0afad-local-paper-output")
build.SOURCE = ROOT / "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
bootstrap = load("proof_0afad_tex_bootstrap", SHARED / "bootstrap_local.py")
bootstrap.main()
environment = build.environment()
os.environ.update(environment)
output = HERE / "paper"
output.mkdir(exist_ok=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
receipt = {
    "schema": 1,
    "recoveryScripts": {str(p.relative_to(ROOT)): sha(p)
                        for p in (SHARED / "build_local.py", SHARED / "bootstrap_local.py")},
    "engine": subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[0],
    "packages": {p.name: sha(p) for p in sorted(build.BASE.glob("*.zip"))},
    "formatSha256": sha(build.OUT / "formats/pdflatex.fmt"),
    "fontMapSha256": sha(build.TREE / "fonts/map/pdftex/local/pdftex.map"),
    "environment": {key: environment[key] for key in (
        "TEXMF", "TEXMFVAR", "TEXMFCONFIG", "TEXMFHOME", "TEXMFOUTPUT", "TEXFORMATS",
        "MKTEXPK", "MKTEXTFM", "MKTEXMF", "MKTEXFMT")},
    "scope": "Original manuscript fonts and source, unchanged shared recovery scripts, task-local TeX files. No system configuration changes.",
}
(output / "tex-environment.json").write_text(json.dumps(receipt, indent=2) + "\n")
runpy.run_path(str(HERE / "build_paper.py"), run_name="__main__")
