import collections
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path('/tmp/relative-universal-f0de/root-main-check')
OLD = 'f2f858fc694796e90d930def19daf7d940044472'
NEW = 'd1cf2d300aa274b477404feb7015d54a418ae919'
PROOF = 'd2755c0c92e57565419fd87610e7736228d4597c'
OUT = ROOT / 'evidence/d1'
OUT.mkdir(parents=True, exist_ok=True)
ENV = dict(os.environ, GIT_NO_LAZY_FETCH='1', GIT_OPTIONAL_LOCKS='0')

def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args], env=ENV)

def entries(commit):
    result = {}
    for row in git('ls-tree', '-r', '-z', commit).split(b'\0'):
        if row:
            head, path = row.split(b'\t', 1)
            mode, kind, oid = head.decode().split()
            result[path.decode()] = (mode, kind, oid)
    return result

old, new, proof = map(entries, (OLD, NEW, PROOF))
changed = sorted(k for k in set(old) | set(new) if old.get(k) != new.get(k))
assert len(changed) == 38
controls = ['AGENTS.md', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
            'tools/lean/ci.py', 'tools/lean/lean_gate.py', 'blueprint/build.py']
assert all(old.get(k) == new.get(k) for k in controls)
preexisting_lean = [k for k in proof if k in new and k.endswith('.lean') and
                   not k.startswith('docs/')]
assert len(preexisting_lean) == 10916
assert all(new.get(k) == proof[k] for k in preexisting_lean)
frozen = ['blueprint/frozen.json', 'blueprint/frozen_layout.json',
          'blueprint/frozen.lock.json', 'blueprint/layout_areas.json']
assert all(old[k] == new[k] for k in frozen)
paths = ['blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
         'blueprint/evidence/complete-source-audit.json']
files = {}
for name in paths:
    oid = new[name][2]
    probe = subprocess.run(['git', '-C', str(ROOT), 'cat-file', '-e', oid],
                           env=ENV, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if probe.returncode:
        subprocess.run(['git', '-C', str(ROOT), '-c', 'gc.auto=0', 'fetch', '--no-tags',
                        '--filter=blob:none', 'origin', oid], check=True, env=ENV)
    raw = git('cat-file', 'blob', oid)
    assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == oid
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    files[name] = {'blob': oid, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

action = 'continuation-analysis--parameter-universal-onto'
required = [action] + ['continuation-analysis--parameter-' + x for x in ('data', 'sections', 'fredholm')]
contracts, status = {}, {}
for name in paths[:2]:
    a = json.loads((ROOT / 'evidence/f2' / name).read_bytes())
    b = json.loads((OUT / name).read_bytes())
    aa, bb = ({n['id']: n for n in x['nodes']} for x in (a, b))
    assert set(aa) == set(bb)
    assert all(aa[k] == bb[k] for k in required)
    contracts[name] = {k: hashlib.sha256((json.dumps(bb[k], ensure_ascii=False,
                    indent=2, sort_keys=True) + '\n').encode()).hexdigest() for k in required}
    status[name] = {'counts': dict(collections.Counter(n['status'] for n in bb.values())),
                    'changed_records': [k for k in aa if aa[k] != bb[k]]}
    assert len(status[name]['changed_records']) == 1
old_audit = json.loads((ROOT / 'evidence/f2' / paths[2]).read_bytes())
new_audit = json.loads((OUT / paths[2]).read_bytes())
assert old_audit['activeContracts'][action] == new_audit['activeContracts'][action]
geometry_path = ROOT / 'evidence/f2/geometry/local-geometry-f2.json'
old_geometry_raw = geometry_path.read_bytes()
geometry = json.loads(old_geometry_raw)
geometry['baseline'] = {'commit': NEW, 'tree': git('rev-parse', NEW + '^{tree}').decode().strip()}
geometry_raw = (json.dumps(geometry, ensure_ascii=False, indent=2) + '\n').encode()
roundtrip = copy.deepcopy(geometry)
roundtrip['baseline'] = json.loads(old_geometry_raw)['baseline']
assert (json.dumps(roundtrip, ensure_ascii=False, indent=2) + '\n').encode() == old_geometry_raw
gpath = OUT / 'local-geometry-d1.json'
gpath.write_bytes(geometry_raw)
report = {
    'schema': 'relative-universal-current-main-d1-rebinding-f0de/v1',
    'proof_acceptance': False,
    'baseline': geometry['baseline'],
    'previous_baseline': OLD,
    'proof': PROOF,
    'changed_paths': changed,
    'full_tree_delta_checked': True,
    'preexisting_project_lean_preserved': len(preexisting_lean),
    'common_controls_preserved': controls,
    'frozen_blob_identities_preserved': {k: new[k][2] for k in frozen},
    'baseline_files': files,
    'complete_predecessor_contracts': contracts,
    'status': status,
    'owned_source_audit_record_preserved': True,
    'geometry_rebinding': {'old_sha256': hashlib.sha256(old_geometry_raw).hexdigest(),
                          'new_sha256': hashlib.sha256(geometry_raw).hexdigest(),
                          'bytes': len(geometry_raw),
                          'only_baseline_changed': True,
                          'all_geometry_and_peer_routes_literal': True},
    'no_active_blueprint_mutation': True
}
(OUT / 'current-main-rebinding.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'directory': str(OUT), 'report': report}, indent=2))
