#!/usr/bin/env python3
"""Synthetic format/admission controls only; these are not Lean proof evidence."""
import copy
import hashlib
import importlib.util
import io
import json
import tarfile
import tempfile
from pathlib import Path

ROOT = Path('/home/agent/jain-4210/validation')
module_spec = importlib.util.spec_from_file_location('receiver', ROOT / 'receive.py')
receiver = importlib.util.module_from_spec(module_spec)
module_spec.loader.exec_module(receiver)
SPEC = json.loads((ROOT / 'receiver-spec.json').read_text())
RESULTS = []


def reject(label, action, fragment):
    try:
        action()
    except ValueError as error:
        if fragment not in str(error):
            raise AssertionError((label, str(error), fragment)) from error
        RESULTS.append({'case': label, 'result': 'rejected as required', 'reason': str(error)})
    else:
        raise AssertionError('Invalid synthetic fixture accepted: ' + label)


def archive_fixture(base, label, rows, inventory=None):
    if inventory is None:
        inventory = {name: hashlib.sha256(body).hexdigest()
                     for name, body, kind in rows if kind == 'regular'}
    marker = json.dumps({'schema': receiver.SCHEMA, 'files_sha256': inventory}).encode()
    archive = base / (label + '.tar.gz')
    with tarfile.open(archive, 'w:gz') as tar:
        for name, body, kind in [('checkpoint.json', marker, 'regular'), *rows]:
            info = tarfile.TarInfo(name)
            if kind == 'link':
                info.type = tarfile.SYMTYPE
                info.linkname = '../../must-not-be-created'
                tar.addfile(info)
            else:
                info.size = len(body)
                tar.addfile(info, io.BytesIO(body))
    out = base / (label + '-out')
    out.mkdir()
    return lambda: receiver.verify_checkpoint(archive, receiver.sha(archive), SPEC, out)


def audit_fixture():
    rows = {kind: [] for kind in ['PUBLIC', 'CONTRACT', 'AXIOMS', 'ORIGIN', 'TOTAL']}
    for i, (name, head) in enumerate(SPEC['required_public_heads'].items()):
        common = {'name': name, 'module': head['module'], 'kind': head['kind'],
                  'type_fingerprint': i}
        rows['PUBLIC'].append({**common, 'type': 'Synthetic fixture type; no proof claim'})
        rows['AXIOMS'].append({**common, 'private': False, 'exported': True,
                               'required_public': True, 'axioms': ['propext']})
        if head['kind'] == 'definition':
            rows['CONTRACT'].append({'name': name, 'module': head['module'],
                                      'body': 'Synthetic fixture body; no proof claim'})
    for owner in SPEC['implementation_roots']:
        heads = [r for r in rows['PUBLIC'] if r['module'] == owner]
        rows['ORIGIN'].append({'module': owner, 'declarations': len(heads), 'private': 0,
            'exported': len(heads), 'required_public': len(heads),
            'required_theorems': sum(r['kind'] == 'theorem' for r in heads),
            'required_definitions': sum(r['kind'] == 'definition' for r in heads),
            'required_inductives': 0, 'distinct_axioms': ['propext']})
    rows['TOTAL'].append({'modules': 6, 'declarations': 24, 'required_public': 24,
        'private': 0, 'exported': 24, 'required_theorems': 21, 'required_definitions': 3,
        'required_inductives': 0, 'allowed_axioms': sorted(receiver.STD3),
        'distinct_axioms': ['propext']})
    return rows


def audit_text(rows):
    return '\n'.join('CONTINUATION_FINITE_ENERGY_' + kind + ' ' + json.dumps(row)
                      for kind, values in rows.items() for row in values)


with tempfile.TemporaryDirectory(prefix='receiver-format-', dir=ROOT) as temp:
    base = Path(temp)
    name = 'runs/123/plan.json'
    body = b'{}'
    normal = [(name, body, 'regular')]
    archive_fixture(base, 'valid', normal)()
    RESULTS.append({'case': 'valid bounded synthetic common-checkpoint container', 'result': 'accepted format'})
    reject('traversal name', archive_fixture(base, 'traversal', [('runs/123/../../escape', body, 'regular')]), 'Unsafe')
    reject('noncanonical name', archive_fixture(base, 'noncanonical', [('runs//123/x', body, 'regular')]), 'Unsafe')
    reject('duplicate member', archive_fixture(base, 'duplicate', normal + normal), 'duplicate')
    reject('symlink member', archive_fixture(base, 'symlink', [(name, b'', 'link')],
            {name: hashlib.sha256(b'').hexdigest()}), 'Non-regular')
    reject('member body corruption', archive_fixture(base, 'corrupt', normal,
            {name: hashlib.sha256(b'different').hexdigest()}), 'size/hash differs')
    reject('missing inventoried member', archive_fixture(base, 'missing', normal,
            {name: hashlib.sha256(body).hexdigest(), 'runs/123/missing': hashlib.sha256(b'').hexdigest()}), 'inventory differs')
    reject('unlisted member', archive_fixture(base, 'unlisted', normal, {}), 'Unlisted')

rows = audit_fixture()
receiver.inspect_audit(audit_text(rows), SPEC)
RESULTS.append({'case': 'complete synthetic six-origin/24-head/three-body transcript', 'result': 'accepted format'})
bad = copy.deepcopy(rows); bad['PUBLIC'].pop()
reject('missing required public head', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'Public-head')
bad = copy.deepcopy(rows); bad['CONTRACT'].pop()
reject('missing contract body', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'Contract-body')
bad = copy.deepcopy(rows); bad['AXIOMS'][0]['axioms'].append('sorryAx')
reject('forbidden recursive axiom', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'forbidden')
bad = copy.deepcopy(rows); bad['PUBLIC'][0]['type_fingerprint'] += 1
reject('mismatched public/actual type', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'Public type/origin')
bad = copy.deepcopy(rows); bad['ORIGIN'][0]['exported'] += 1
reject('wrong actual-origin exported count', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'counts differ')
bad = copy.deepcopy(rows); bad['TOTAL'][0]['private'] += 1
reject('wrong exhaustive total', lambda: receiver.inspect_audit(audit_text(bad), SPEC), 'totals differ')
report = {'scope': 'Synthetic archive/transcript admission controls; not Lean proof or producer evidence',
          'receiver_git_blob': '81151e7f289cd4f0dcfdf1daacc42c5420cbd42e',
          'receiver_sha256': receiver.sha(ROOT / 'receive.py'), 'results': RESULTS,
          'cases': len(RESULTS), 'proof_compilation': False, 'network_execution': False}
(ROOT / 'receiver-format-review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
