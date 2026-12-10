#!/usr/bin/env python3
"""Tiny transport-only fixture; no Lean, API mutation, or mathematical acceptance."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import tarfile
import tempfile
from unittest.mock import patch

sys.dont_write_bytecode = True
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--controller-root', required=True, type=Path)
parser.add_argument('--report', required=True, type=Path)
args = parser.parse_args()
root = args.controller_root.resolve()
helper_path = root / 'tools/lean/continuation_injectivity_ea06_staged.py'
base_path = root / 'tools/lean/continuation_injectivity_ea06_hosted.py'
if not base_path.exists():
    base_path = root / 'original/base.py'
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
helper_sha = sha(helper_path)
assert helper_sha == '4f6ae5b3d97b0cc9a6b5e23e12e067a0cebd396b7b9f021ca3afdc19906f0159'
assert sha(base_path) == '61281c98fe162e45b83f6851d911f28994a76acff3501f7bc2af39c66a427810'
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
s, base = load('transport_retry_fixture', helper_path), load('transport_frozen_fixture', base_path)
assert (s.RAW_TRANSPORT_LIMIT, s.ARCHIVE_TRANSPORT_LIMIT, s.MANIFEST_TRANSPORT_LIMIT) == (8*1024**3, 2*1024**3, 16*1024**2)

with tempfile.TemporaryDirectory() as directory:
    fixture = Path(directory)
    repo, controller = fixture / 'proof', fixture / 'controller'
    repo.mkdir(); controller.mkdir()
    state = repo / '.lean-ci'
    run = state / 'runs' / ('continuation-injectivity-ea06-' + base.PROOF)
    run.mkdir(parents=True)
    def put(path, raw):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    for module in base.OWNED + base.EXTRA:
        put(repo.joinpath(*module.split('.')).with_suffix('.lean'), ('-- fixture ' + module + '\n').encode())
    for name in (*base.CONTROLS, base.MANIFEST):
        put(repo / name, ('fixture source control ' + name + '\n').encode())
    for name in (base.HELPER, base.WORKFLOW):
        put(controller / name, ('fixture controller ' + name + '\n').encode())
    for name in ('plan.json','summary.json','strict-results.json','strict-inherited.json'):
        put(run / name, ('{"fixture": "' + name + '"}\n').encode())
    for module in base.OWNED:
        put(run / 'logs' / (module + '.log'), ('complete untruncated log ' + module + '\n').encode())
        stem = run / 'strict' / Path(*module.split('.'))
        for suffix in base.PARTS:
            put(Path(str(stem) + suffix), ('facet ' + module + suffix + '\n').encode())
    for module in base.EXTRA:
        stem = repo / '.lake/build/lib/lean' / Path(*module.split('.'))
        for suffix in base.PARTS:
            put(Path(str(stem) + suffix), ('prerequisite ' + module + suffix + '\n').encode())
    audit_log = run / 'logs' / (base.PREFIX + 'Audit.log')
    os.link(audit_log, run / 'logs/fresh-driver.log')
    assert audit_log.stat().st_ino == (run / 'logs/fresh-driver.log').stat().st_ino
    put(run / 'strict/JainFirst/Borrowed.olean', b'borrowed body must never enter transport\n')
    put(run / 'strict' / Path(*base.OWNED[0].split('.')).with_suffix('.unlisted'), b'not a selected facet\n')
    def output(name):
        out = fixture / name; out.mkdir()
        put(out / 'identity.json', b'{"fixture":true}\n')
        put(out / 'staged-finishes/strict.json', b'{"fixture":true}\n')
        put(out / 'controller-source/new-helper.log', b'exact literal controller fixture\n')
        put(out / 'old/packet/manifest.json', b'excluded previous packet\n')
        put(out / 'runtime.tar.gz', b'excluded runtime archive\n')
        return out
    original, current, capped = output('original'), output('current'), output('capped')
    with patch.object(base, '__file__', str(controller / base.HELPER)), patch.object(s, '__file__', str(controller / s.HELPER)), patch.object(base, 'get', return_value='f'*40):
        base.pack(repo, state, original)
        s.pack_large(base, repo, state, current)
        expected = json.loads((original / 'packet/manifest.json').read_text())
        actual = json.loads((current / 'packet/manifest.json').read_text())
        assert actual == expected
        inventory = expected['files']
        assert len([name for name in inventory if name.startswith('run/strict/')]) == 78
        assert {name for name in inventory if name.startswith('run/logs/')} == {
            'run/logs/' + module + '.log' for module in base.OWNED} | {'run/logs/fresh-driver.log'}
        assert not any('Borrowed' in name or name.endswith('.unlisted') or 'runtime.tar.gz' in name or 'old/packet/' in name for name in inventory)
        with tarfile.open(current / 'packet/evidence.tar.gz') as archive:
            members = archive.getmembers()
            assert len(members) == len(inventory) + 1
            assert {member.name for member in members} == {'manifest.json', *inventory}
            assert all(member.isfile() and not member.islnk() and not member.issym() for member in members)
            for member in members:
                if member.name == 'manifest.json': continue
                raw = archive.extractfile(member).read()
                assert len(raw) == inventory[member.name]['bytes']
                assert hashlib.sha256(raw).hexdigest() == inventory[member.name]['sha256']
        snapshot = fixture / 'current-transport/independent-raw'
        assert {p.relative_to(snapshot).as_posix() for p in snapshot.rglob('*') if p.is_file()} == {'manifest.json', *inventory}
        for name, row in inventory.items(): assert sha(snapshot / name) == row['sha256']
        try:
            with patch.object(s, 'ARCHIVE_TRANSPORT_LIMIT', 1):
                s.pack_large(base, repo, state, capped)
        except ValueError as error:
            assert 'Compressed raw archive exceeds' in str(error)
        else:
            raise AssertionError('One-byte compressed limit was not enforced')
        assert not (capped / 'packet').exists()
        assert (capped / 'packet-pending/evidence.tar.gz').stat().st_size <= 1
        fallback = fixture / 'capped-transport/independent-raw'
        assert json.loads((fallback / 'manifest.json').read_text()) == expected
        assert {p.relative_to(fallback).as_posix() for p in fallback.rglob('*') if p.is_file()} == {'manifest.json', *inventory}
        for name, row in inventory.items(): assert sha(fallback / name) == row['sha256']
        assert (fixture / 'capped-transport/snapshot-complete.json').is_file()
        failed = json.loads((fixture / 'capped-transport/summary.json').read_text())
        assert failed['status'] == 'failed' and 'Compressed raw archive exceeds' in failed['error']
        assert (fixture / 'capped-transport/pack-error.log').is_file()
    member_count = len(inventory)
assert sha(helper_path) == helper_sha
report = {'schema':'ea06-large-pack-transport-fixture/v1','helper_sha256':helper_sha,
    'frozen_base_sha256':sha(base_path),'test_harness_sha256':sha(Path(__file__)),
    'selected_file_count':member_count,'owned_facets':78,'owned_logs':13,
    'original_collector_inventory_and_manifest_exactly_equal':True,
    'complete_selected_member_roundtrip':True,'duplicate_inode_members_serialized_as_regular':True,
    'borrowed_bodies_and_previous_packets_excluded':True,
    'forced_one_byte_archive_limit_enforced_before_disk_overrun':True,
    'forced_cap_preserves_complete_snapshot_and_manifest':True,
    'forced_cap_publishes_failed_summary_without_packet':True,
    'proof_or_compiler_executions':0,'network_calls':0,
    'acceptance':'transport-boundary-fixture-only-no-proof-or-Audit-acceptance'}
args.report.parent.mkdir(parents=True,exist_ok=True)
args.report.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report,indent=2,sort_keys=True))
