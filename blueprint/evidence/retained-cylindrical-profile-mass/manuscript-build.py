from pathlib import Path
import os
import subprocess
import sys

base = Path('/tmp/jain-606cb51aed47-build/paper')
source = Path('/tmp/jain-606cb51aed47/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex')
deps = Path('/workspace/scratch/84569d99bcc6/paper-build/deps')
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
    deps / 'txfonts/dvips/txfonts.map',
    deps / 'kpfonts/fonts/map/kpfonts.map',
    deps / 'newpx/map/newpx.map',
    deps / 'newtx/map/newtx.map',
]
entries = {}
for p in maps:
    for line in p.read_text().splitlines():
        if line.strip() and not line.startswith(('%', '#')):
            entries[line.split()[0]] = line
(base / 'pdftex.map').write_text('\n'.join(entries.values()) + '\n')
args = ['pdflatex', '-fmt=pdflatex', '-halt-on-error', '-interaction=nonstopmode',
        '-file-line-error', '-recorder', f'-output-directory={base}', str(source)]
with (base / 'paper-build.log').open('a') as log:
    print('COMMAND', repr(args), file=log, flush=True)
    result = subprocess.run(args, cwd=base, env=env, stdout=log, stderr=subprocess.STDOUT)
print('pdflatex exit', result.returncode)
print((base / 'paper-build.log').read_text()[-4500:])
sys.exit(result.returncode)
