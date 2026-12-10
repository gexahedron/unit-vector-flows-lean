"""Mechanical, local-only assembly and source-derivation record; never executes the adapter."""
import ast
import hashlib
import json
from pathlib import Path
import pprint

ROOT = Path(__file__).resolve().parent
REF = ROOT / 'reference'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def segment(source, name):
    node = next(n for n in ast.parse(source).body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef)) and n.name == name)
    return '\n'.join(source.splitlines()[node.lineno - 1:node.end_lineno]) + '\n'


def main():
    peer = (REF / 'peer_exporter.py').read_text()
    publisher = (REF / 'peer_publisher.py').read_text()
    geometry = (REF / 'prepare_target_layout_raw_f37.py').read_text()
    assert digest(peer.encode()) == '5cbd34638c0f078271c0d69e9c5a001e6cdc491b19b67aa34ea803dd8ac5a5d2'
    assert digest(publisher.encode()) == '1ac1814544cdb1380530e28f30e0d98d819acf5f40aa1310b06067226988ade9'
    assert digest(geometry.encode()) == '43bb1e05765ee5451cdafc7b947527cdcad0c5dfecc543e6fb96b8e66a298175'
    reader_path = REF / 'read_dag_evidence_v2.py'
    reader = reader_path.read_text()
    assert digest(reader.encode()) == '336c7a6d505717e973311d6873b60e5474aeb390eec0d8116b0d1f69e902d91c'
    names = ('require', 'sha', 'encoded', 'unique', 'decode', 'hex_hash', 'relative', 'plain_file',
             'record', 'git', 'tree_record', 'tracked', 'changed_paths', 'refs_digest', 'workspace',
             'write_new', 'file_record')
    copied = [(name, segment(peer, name), 'peer_exporter.py') for name in names]
    copied += [(name, segment(geometry, name), 'prepare_target_layout_raw_f37.py') for name in ('groups', 'strip_groups')]
    copied += [(name, segment(publisher, name), 'peer_publisher.py') for name in
               ('svg_inventory', 'span', 'child_values', 'check_peer_records')]
    assignments = {}
    for node in ast.parse(reader).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in ('EXPECTED_OWNERS', 'EXPECTED_REQUIRED', 'EXPECTED_SUPPLEMENTAL', 'EXPECTED_DEFINITION_BODIES'):
                assignments[name] = ast.literal_eval(node.value)
    assert len(assignments) == 4
    exported = segment(peer, 'export')
    marker = 'CONTINUATION_ENERGY_PUBLICATION_BLOBS_5B52 '
    assert exported.count(marker) == 1
    export = exported.replace(marker, 'RELATIVE_UNIVERSAL_BLUEPRINT_BLOBS_F0DE ')
    owned = (ROOT / 'adapter_owned.py.part').read_text()
    assert owned.count('\ndef request_template():\n') == 1
    owned_constants, owned_functions = owned.split('\ndef request_template():\n')
    owned = '\ndef request_template():\n' + owned_functions
    assert owned.count('\ndef main():\n') == 1
    before_main, after_main = owned.split('\ndef main():\n')
    header = '''#!/usr/bin/env python3
"""INACTIVE candidate: accepted-source blueprint build and immutable-blob export.

The disabled request has no seven-origin acceptance. No preparation or network
write is allowed without complete committed independent acceptance and exact
source bindings. Runs the unchanged ordinary blueprint/build.py without token
environment variables, then exports only eight blueprint files and four owned
receipts. Never runs Lean or creates trees, commits, refs or acceptance statuses.
"""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import xml.etree.ElementTree as ET

'''
    constants = '\n\n'.join(k + ' = ' + pprint.pformat(v, sort_dicts=False, width=110) for k, v in assignments.items()) + '\n\n'
    source = header + owned_constants + '\n\n' + '\n\n'.join(x[1].rstrip() for x in copied) + '\n\n' + constants + before_main + '\n\n' + export + '\ndef main():\n' + after_main
    ast.parse(source)
    target = ROOT / 'relative_universal_blueprint_export_f0de.py'
    target.write_text(source)
    report = {
        'schema': 'relative-universal-blueprint-adapter-source-derivation-v1',
        'status': 'inactive-source-candidate; no enabled request, build, export or proof acceptance',
        'source_checkpoint': '3278820b8d22a12daf991cc7aef7303696b3ac4b',
        'peer_main': 'f37fedbbbe9adba7ea94f8600dd733dfc5bef659',
        'peer_exporter_blob': '883c3994b59fdab3a09c778dfee856cfd91fa484',
        'copied_functions': [{'name': name, 'source': origin, 'bytes': len(text.encode()), 'sha256': digest(text.encode()),
                              'exact_in_candidate': segment(source, name) == text} for name, text, origin in copied],
        'export_transport': {'original_sha256': digest(exported.encode()), 'candidate_sha256': digest(export.encode()),
                             'only_change': 'terminal marker CONTINUATION_ENERGY_PUBLICATION_BLOBS_5B52 -> RELATIVE_UNIVERSAL_BLUEPRINT_BLOBS_F0DE',
                             'exact_inverse': segment(source, 'export').replace('RELATIVE_UNIVERSAL_BLUEPRINT_BLOBS_F0DE ', marker) == exported},
        'literal_seven_audit_inventory': {'reader_sha256': digest(reader.encode()), 'assignments': list(assignments),
                                        'values_exact': True},
        'owned_adapter_changes': ['disabled request and actual seven-origin acceptance bindings',
                                  'exact current baseline with complete predecessor-record hashes and original target/local geometry preconditions',
                                  'separately reviewed current source mapping; original 327 mathematical deductions preserved',
                                  'separately reviewed current incident-route capsule; historical pruned parent is never restored',
                                  'unchanged normal build and complete peer JSON/raw-record/XML preservation without baseline normalization',
                                  'exact eight-blueprint plus four-receipt output inventory'],
        'candidate': {'file': target.name, 'bytes': len(source.encode()), 'sha256': digest(source.encode())},
    }
    assert all(x['exact_in_candidate'] for x in report['copied_functions']) and report['export_transport']['exact_inverse']
    (ROOT / 'derivation.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps(report['candidate']))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required')
    main()
