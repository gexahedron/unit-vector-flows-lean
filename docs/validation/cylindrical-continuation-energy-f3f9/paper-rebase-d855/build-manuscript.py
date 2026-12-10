from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import zipfile

base = Path('/workspace/scratch/f3f967baf236/repo/.lean-ci/paper-main-d855-build')
source = Path('/workspace/scratch/f3f967baf236/repo/.lean-ci/paper-main-d855-build/s2_flows_bridgeless_graphs.tex')
deps = Path('/workspace/scratch/abd9a0d4d9dc/manuscript-merge-12c/build/deps')

env = os.environ.copy()
env['TEXINPUTS'] = ':'.join([
    '.', str(source.parent), str(deps) + '//',
    '/usr/share/texlive/texmf-dist/tex/latex//',
    '/usr/share/texlive/texmf-dist/tex/generic//',
    '/usr/share/texmf/tex/latex//', '/usr/share/texmf/tex/generic//',
    '/usr/share/texlive/texmf-dist/tex//', ''])
for variable, kind in [('TFMFONTS','tfm'), ('VFFONTS','vf'), ('T1FONTS','type1'),
                       ('ENCFONTS','enc'), ('TEXFONTMAPS','map')]:
    env[variable] = ':'.join([
        '.', str(deps) + '//',
        f'/usr/share/texlive/texmf-dist/fonts/{kind}//',
        f'/usr/share/texmf/fonts/{kind}//', ''])
env['TEXFORMATS'] = '/workspace/scratch/75d020dd558e/jain1_work:'
env['TEXMFVAR'] = str(base / 'texmf-var')
env['TEXMFCONFIG'] = str(base / 'texmf-config')
maps = [
    Path('/workspace/scratch/75d020dd558e/jain1_work/pdftex.map'),
    Path('/usr/share/texlive/texmf-dist/fonts/map/dvips/txfonts/txfonts.map'),
    deps / 'kpfonts/fonts/map/kpfonts.map',
    deps / 'newpx/map/newpx.map',
    deps / 'newtx/map/newtx.map',
]
entries = {}
for path in maps:
    for line in path.read_text().splitlines():
        if line.strip() and not line.startswith(('%', '#')):
            entries[line.split()[0]] = line
(base / 'pdftex.map').write_text('\n'.join(entries.values()) + '\n')
args = ['pdflatex', '-fmt=pdflatex', '-halt-on-error', '-interaction=nonstopmode',
        '-file-line-error', '-recorder', f'-output-directory={base}', str(source)]
status = 0
for run in range(1, 4):
    log_path = base / f'pdflatex-pass-{run}.log'
    with log_path.open('w') as log:
        print('COMMAND', repr(args), file=log, flush=True)
        result = subprocess.run(args, cwd=base, env=env, stdout=log, stderr=subprocess.STDOUT)
    print(f'pdflatex pass {run}: exit {result.returncode}', flush=True)
    status = result.returncode
    if status:
        print(log_path.read_text()[-5000:])
        break
if not status:
    record = {'source': str(source), 'texSha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'fontArchives': {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(deps.glob('*.zip'))}}
    (base / 'build-provenance.json').write_text(json.dumps(record, indent=2) + '\n')
sys.exit(status)
