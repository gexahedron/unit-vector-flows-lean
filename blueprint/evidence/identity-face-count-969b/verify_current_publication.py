#!/usr/bin/env python3
"""Replay the original accepted identity-input check in the current checkout."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    folder = repo / 'blueprint/evidence/identity-face-count-969b'
    script = folder / 'verify_reapply_source_closure_c20.py'
    original = json.loads((folder / 'reapply-source-closure-c20.json').read_text())
    assert hashlib.sha256(script.read_bytes()).hexdigest() == original['script_sha256'],         'Original read-only input verifier changed'
    spec = importlib.util.spec_from_file_location('original_identity_input_check', script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.REPO = repo
    module.CURRENT = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD']).decode().strip()
    module.REPORT = args.report.resolve() if args.report else         Path(tempfile.mkdtemp(prefix='identity-publication-check-', dir='/private/tmp')) / 'closure.json'
    module.main()


if __name__ == '__main__':
    main()
