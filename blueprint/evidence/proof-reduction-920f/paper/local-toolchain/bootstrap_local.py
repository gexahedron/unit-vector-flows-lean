#!/usr/bin/env python3
"""Recreate the isolated pdfLaTeX environment from official CTAN bundles.

Run this beside build_local.py on the same base TeX installation. Exact bundle
hashes are required, so changed upstream packages cannot silently change fonts.
Only task-specific /tmp directories are written. No manuscript is modified.
"""
import concurrent.futures
import hashlib
from pathlib import Path
import shutil
import subprocess
import urllib.request
import zipfile

import build_local as build

PACKAGES = {
    'kpfonts': ('https://mirrors.ctan.org/fonts/kpfonts.zip', 'fe62a081aa0a4019c5a97845e1ccb330856483774ce0afa93a2a2f90d4ef2d0a'),
    'newpx': ('https://mirrors.ctan.org/fonts/newpx.zip', 'a5705119752a634a4db511a198fb1de4b876da1b07a7f49e0e3443939750fb55'),
    'newtx': ('https://mirrors.ctan.org/fonts/newtx.zip', 'bbe07d4ad91ade9f61326e59f2f3bf389b4ace1c0c1ef2e8c85377e4e2535f4e'),
    'thmtools': ('https://mirrors.ctan.org/macros/latex/contrib/thmtools.zip', '2b9745dfaaf8f15232dfff25b657ac3dc18dbae2a01711027a77a09f1f201f77'),
    'kastrup': ('https://mirrors.ctan.org/macros/generic/kastrup.zip', 'c3ec4e73ca69bc2f8e813c01618b670a936e24a465228ccf06b8c6ae28f7220e'),
}

def acquire(item):
    name, (url, expected) = item
    archive = build.BASE / (name+'.zip')
    if not archive.exists():
        with urllib.request.urlopen(url, timeout=40) as response:
            archive.write_bytes(response.read())
    actual = hashlib.sha256(archive.read_bytes()).hexdigest()
    if actual != expected:
        raise RuntimeError(f'{name}: SHA256 changed; expected {expected}, found {actual}')
    package_root = build.BASE / 'packages'
    if not (package_root/name).exists():
        with zipfile.ZipFile(archive) as zip_file:
            for entry in zip_file.infolist():
                candidate = (package_root/entry.filename).resolve()
                if not candidate.is_relative_to(package_root.resolve()):
                    raise RuntimeError(f'Unsafe archive member: {entry.filename}')
            zip_file.extractall(package_root)
    print(name, actual, flush=True)

def run(command, cwd, log):
    result = subprocess.run(command, cwd=cwd, env=build.environment(),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log.write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f'{command} failed; see {log}')

def main():
    build.BASE.mkdir(exist_ok=True)
    build.OUT.mkdir(exist_ok=True)
    for sub in ('var','config','formats'):
        (build.OUT/sub).mkdir(exist_ok=True)
    config = build.TREE/'tex/generic/config'
    config.mkdir(parents=True, exist_ok=True)
    (config/'language.dat').write_text('english hyphen.tex\n')
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        for result in pool.map(acquire, PACKAGES.items()):
            pass
    if not (build.OUT/'formats/pdflatex.fmt').exists():
        run(['pdflatex','-ini','-etex','-interaction=nonstopmode','-halt-on-error',
             '-jobname=pdflatex','pdflatex.ini'], build.OUT/'formats', build.OUT/'format-build.stdout')
    for relative, installer, product in (
        ('thmtools/source','thmtools.ins','thmtools.sty'),
        ('kastrup','binhex.ins','binhex.tex'),
    ):
        source = build.BASE/'packages'/relative
        if not (source/product).exists():
            run(['pdflatex','-interaction=nonstopmode','-halt-on-error',installer],
                source, source/'generation.stdout')
    generic = build.TREE/'tex/generic/kastrup'
    generic.mkdir(parents=True, exist_ok=True)
    shutil.copy2(build.BASE/'packages/kastrup/binhex.tex', generic/'binhex.tex')
    build.setup()
    print('Ready: import build_local.environment() for the process-local TeX environment.')

if __name__ == '__main__':
    main()
