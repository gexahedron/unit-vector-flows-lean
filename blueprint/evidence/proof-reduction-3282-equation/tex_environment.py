#!/usr/bin/env python3
"""Use existing pinned TeX assets read-only with a private build directory."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
TREE = Path('/tmp/proof-0afad-texmf')
FORMAT = Path('/tmp/proof-0afad-local-paper-output/formats/pdflatex.fmt')
OUT = Path('/tmp/proof-3282-equation-paper-runtime')
for sub in ('config','var','formats'):
    (OUT/sub).mkdir(parents=True,exist_ok=True)
assert TREE.is_dir() and FORMAT.is_file()
shutil.copyfile(FORMAT,OUT/'formats/pdflatex.fmt')
roots=[str(TREE),str(OUT/'config'),str(OUT/'var'),'/usr/share/texlive/texmf-dist','/usr/share/texmf','/etc/texmf']
env=dict(TEXMF='{'+','.join(roots)+'}',TEXMFVAR=str(OUT/'var'),TEXMFCONFIG=str(OUT/'config'),
         TEXMFHOME=str(TREE),TEXMFOUTPUT=str(OUT),TEXFORMATS=str(OUT/'formats')+'//:',
         MKTEXPK='0',MKTEXTFM='0',MKTEXMF='0',MKTEXFMT='0')
os.environ.update(env)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipt={'schema':1,'engine':subprocess.check_output(['pdflatex','--version'],text=True).splitlines()[0],
         'formatSha256':sha(FORMAT),'fontMapSha256':sha(TREE/'fonts/map/pdftex/local/pdftex.map'),
         'packages':{p.name:sha(p) for p in Path('/tmp/proof-0afad-local-tex').glob('*.zip')},
         'environment':env,'scope':'Original fonts and existing pinned assets read-only; task-owned format/config/output directories. No system or peer files modified.'}
(HERE/'paper').mkdir(exist_ok=True)
(HERE/'paper/tex-environment.json').write_text(json.dumps(receipt,indent=2)+'\n')
runpy.run_path(str(HERE/'build_paper.py'),run_name='__main__')
