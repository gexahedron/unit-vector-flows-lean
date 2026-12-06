#!/usr/bin/env python3
"""Require Git's exact advertised old/new tuple for the sole nonforced update."""
import json
import os
from pathlib import Path
import sys

REMOTE = 'https://github.com/gexahedron/unit-vector-flows-lean.git'
REF = 'refs/heads/codex/trine-regional-continuity-20261206-ecb52'
OLD = '3ef4622c4de235583424cc1261a04d03568de9b0'
NEW = '6e1072ef7211ee2e934d9eeeb5aec4a8d9776ddd'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


require(sys.argv[1:] == ['origin', REMOTE], 'Unexpected push remote')
lines = sys.stdin.read().splitlines()
require(len(lines) == 1, 'Expected exactly one push update')
require(lines[0].split() == [NEW, NEW, REF, OLD], 'Advertised update differs from the exact reviewed CAS')
private = Path(os.environ['JAIN_DELIVERY_PRIVATE_DIR'])
marker = Path(os.environ['JAIN_DELIVERY_GUARD_MARKER'])
require(private.is_absolute() and private.is_dir() and not private.is_symlink(), 'Invalid private guard directory')
require(marker == private / 'advertised-old-guard.json' and not marker.exists() and not marker.is_symlink(),
        'Guard marker must be absent and used once')
with marker.open('x') as stream:
    json.dump({'remote': REMOTE, 'ref': REF, 'old': OLD, 'new': NEW,
               'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT']}, stream)
    stream.write('\n')
