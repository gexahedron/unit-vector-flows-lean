#!/usr/bin/env python3
"""Isolated original-font pdfLaTeX build; no system or repository writes."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

BASE = Path('/tmp/7cbd-local-tex')
TREE = Path('/tmp/7cbd-texmf')
OUT = Path('/tmp/7cbd-local-paper-output')
SOURCE = Path('/tmp/jain-simplify-7cbd/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex')

def copy_tree(src, dst):
    dst.mkdir(parents=True, exist_ok=True)
    shutil.copytree(src, dst, dirs_exist_ok=True)

def setup():
    OUT.mkdir(exist_ok=True)
    for sub in ('var', 'config', 'formats'):
        (OUT / sub).mkdir(exist_ok=True)
    kp = BASE / 'packages/kpfonts'
    px = BASE / 'packages/newpx'
    tx = BASE / 'packages/newtx'
    copy_tree(kp / 'latex', TREE / 'tex/latex/kpfonts')
    copy_tree(px / 'tex', TREE / 'tex/latex/newpx')
    copy_tree(tx / 'tex', TREE / 'tex/latex/newtx')
    thm_target = TREE / 'tex/latex/thmtools'
    thm_target.mkdir(parents=True, exist_ok=True)
    for path in (BASE/'packages/thmtools/source').glob('*.sty'):
        shutil.copy2(path, thm_target/path.name)
    for pkg, src, names in (
        ('kpfonts', kp / 'fonts', {'afm':'afm','vf':'vf','tfm':'tfm','pfb':'type1','enc':'enc','map':'map'}),
        ('newpx', px, {'afm':'afm','vf':'vf','tfm':'tfm','type1':'type1','enc':'enc','map':'map','opentype':'opentype'}),
        ('newtx', tx, {'afm':'afm','vf':'vf','tfm':'tfm','type1':'type1','enc':'enc','map':'map','opentype':'opentype'}),
    ):
        for folder, typ in names.items():
            target = TREE / 'fonts' / typ / ('dvips' if typ in ('map','enc') else 'public') / pkg
            copy_tree(src / folder, target)
    config = TREE / 'tex/generic/config'
    config.mkdir(parents=True, exist_ok=True)
    (config / 'language.dat').write_text('english hyphen.tex\n')

    maps = sorted(Path('/usr/share/texlive/texmf-dist/fonts/map/dvips/amsfonts').glob('*.map'))
    maps += [Path('/usr/share/texmf/fonts/map/dvips/lm/lm.map')]
    for rel in ('psnfss/pazo.map','pxfonts/pxfonts.map','txfonts/txfonts.map','rsfs/rsfs.map','wasy-type1/wasy.map'):
        maps.append(Path('/usr/share/texlive/texmf-dist/fonts/map/dvips') / rel)
    maps += [TREE / 'fonts/map/dvips/kpfonts/kpfonts.map', TREE / 'fonts/map/dvips/newtx/newtx.map', TREE / 'fonts/map/dvips/newpx/newpx.map']
    entries = {}
    for path in maps:
        for line in path.read_text().splitlines():
            if line.strip() and not line.lstrip().startswith(('%','#')):
                entries[line.split()[0]] = line
    mapdir = TREE / 'fonts/map/pdftex/local'
    mapdir.mkdir(parents=True, exist_ok=True)
    (mapdir / 'pdftex.map').write_text('% Task-local original font maps\n' + '\n'.join(entries.values()) + '\n')
    (OUT / 'map-sources.json').write_text(json.dumps([str(p) for p in maps], indent=2) + '\n')

def environment():
    env = dict(os.environ)
    roots = [str(TREE), str(OUT/'config'), str(OUT/'var'), '/usr/share/texlive/texmf-dist', '/usr/share/texmf', '/etc/texmf']
    env.update(TEXMF='{'+','.join(roots)+'}', TEXMFVAR=str(OUT/'var'), TEXMFCONFIG=str(OUT/'config'),
               TEXMFHOME=str(TREE), TEXMFOUTPUT=str(OUT), TEXFORMATS=str(OUT/'formats')+'//:',
               MKTEXPK='0', MKTEXTFM='0', MKTEXMF='0', MKTEXFMT='0')
    return env

def main():
    setup()
    env = environment()
    before = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    version = subprocess.run(['pdflatex','--version'],capture_output=True,text=True,check=True).stdout.splitlines()[0]
    receipt = {'source':str(SOURCE), 'source_sha256':before, 'tex_version':version,
               'package_sha256':{p.stem:hashlib.sha256(p.read_bytes()).hexdigest() for p in BASE.glob('*.zip')},
               'environment':{k:env[k] for k in ('TEXMF','TEXMFVAR','TEXMFCONFIG','TEXMFHOME','TEXMFOUTPUT','TEXFORMATS')},
               'passes':[]}
    if not (OUT/'formats/pdflatex.fmt').is_file():
        cmd = ['pdflatex','-ini','-etex','-interaction=nonstopmode','-halt-on-error','-jobname=pdflatex','pdflatex.ini']
        proc = subprocess.run(cmd,cwd=OUT/'formats',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (OUT/'format-build.stdout').write_text(proc.stdout)
        if proc.returncode:
            print(proc.stdout[-6000:]); return proc.returncode
    for number in range(1,4):
        cmd = ['pdflatex','-interaction=nonstopmode','-halt-on-error','-file-line-error','-recorder',
               '-output-directory='+str(OUT),str(SOURCE)]
        proc = subprocess.run(cmd,cwd=SOURCE.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        (OUT/f'pass-{number}.stdout').write_text(proc.stdout)
        receipt['passes'].append({'pass':number,'returncode':proc.returncode,'command':cmd})
        print('pass',number,'exit',proc.returncode,flush=True)
        print(proc.stdout[-2200:],flush=True)
        if proc.returncode: break
    after = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    receipt['source_unchanged'] = before == after
    pdf = OUT / (SOURCE.stem+'.pdf')
    if pdf.is_file():
        receipt['pdf_sha256'] = hashlib.sha256(pdf.read_bytes()).hexdigest()
        receipt['pdf_bytes'] = pdf.stat().st_size
    (OUT/'build-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    if before != after:
        raise RuntimeError('Source changed during build; rerun against stable source')
    return proc.returncode

if __name__ == '__main__':
    sys.exit(main())
