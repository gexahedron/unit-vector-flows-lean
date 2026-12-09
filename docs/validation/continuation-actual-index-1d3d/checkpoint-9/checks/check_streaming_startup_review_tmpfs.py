#!/usr/bin/env python3
"""Bounded, independent startup-state checks. Does not invoke Lean or a driver."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import sys
import tempfile

ROOT = Path('/home/agent/jain-1d3d/build')
resource.setrlimit(resource.RLIMIT_AS, (256 * 1024 * 1024, 256 * 1024 * 1024))
sys.path.insert(0, str(ROOT))
import streaming_state as state

spec = importlib.util.spec_from_file_location('streaming_driver_review', ROOT/'qualified_build.streaming.py')
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
bound_sources = [ROOT/'streaming_state.py', ROOT/'qualified_build.streaming.py']
before = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in bound_sources}
checks = []


def record(name):
    checks.append(name)


def expect_rejection(name, fn):
    try:
        fn()
    except (ValueError, TypeError, KeyError, json.JSONDecodeError):
        record(name)
        return
    raise AssertionError('Invalid fixture accepted: ' + name)


def canonical(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    return path


def read_members(path, field='modules', kind='{', scalars=('schema',)):
    statistics = {}
    rows = list(state.object_members(path, field, kind, statistics, scalars))
    return rows, statistics


with tempfile.TemporaryDirectory(prefix='streaming-review-', dir=Path('/home/agent/jain-1d3d')) as directory:
    tmp = Path(directory)
    normal = canonical(tmp/'normal.json', {
        'modules': {'A.escaped': {'nested': {'value': 'a"b\\c\n\u2603'}, 'array': [1, 2]},
                    'B.next': {'empty': {}}},
        'schema': 'fixture-v1', 'unused': {'deep': [1, {'z': True}]}})
    rows, statistics = read_members(normal)
    assert dict(rows) == json.loads(normal.read_text())['modules']
    assert statistics['file_sha256'] == hashlib.sha256(normal.read_bytes()).hexdigest()
    assert statistics['member_count'] == 2 and statistics['target_sections'] == 1
    assert statistics['scalar_fields'] == {'schema': 'fixture-v1'}
    record('canonical nested/escaped members exactly match standard JSON and whole-file digest')

    for suffix, value in [('first', {'modules': {}, 'schema': 'fixture-v1'}),
                          ('last', {'schema': 'fixture-v1', 'modules': {}})]:
        path = tmp/('empty-' + suffix + '.json')
        path.write_text(json.dumps(value, indent=2) + '\n')
        rows, statistics = read_members(path)
        assert rows == [] and statistics['member_count'] == 0
        assert statistics['target_sections'] == 1
        record('canonical empty target object in ' + suffix + ' position')

    duplicate = tmp/'duplicate-section.json'
    duplicate.write_text('{\n  "modules": {},\n  "modules": {},\n  "schema": "fixture-v1"\n}\n')
    expect_rejection('duplicate target section rejected', lambda: read_members(duplicate))
    truncated = tmp/'truncated-entry.json'
    truncated.write_text('{\n  "modules": {\n    "A": {\n      "value": 1\n')
    expect_rejection('truncated target entry rejected', lambda: read_members(truncated))
    absent = canonical(tmp/'missing-target.json', {'schema': 'fixture-v1'})
    expect_rejection('missing target object rejected', lambda: read_members(absent))

    for name, content in [('missing-root-close', normal.read_text().removesuffix('}\n')),
                          ('trailing-junk', normal.read_text() + 'junk\n')]:
        bad = tmp/(name + '.json')
        bad.write_text(content)
        expect_rejection(name + ' rejected', lambda bad=bad: read_members(bad))

    oversized = canonical(tmp/'oversized-line.json', {'modules': {'A': {'x': 'x' * 65536}}, 'schema': 'fixture-v1'})
    expect_rejection('over-64KiB line rejected', lambda: read_members(oversized))
    oversized_member = canonical(tmp/'oversized-member.json', {'modules': {'A': {'x': ['a'] * 100}}, 'schema': 'fixture-v1'})
    expect_rejection('over-bound member rejected', lambda: list(state.object_members(oversized_member, 'modules', '{', {}, max_member_bytes=128)))

    memo_schema = 'jain-1d3d-measured-file-hashes/v1'
    first_stamp = [1, 2, 3, 4, 5]
    second_stamp = [1, 2, 3, 4, 6]
    first_digest, second_digest = '1' * 64, '2' * 64
    name = str(tmp/'measured-file')
    base = canonical(tmp/'memo.json', {'schema': memo_schema, 'files': {name: [first_stamp, first_digest]}})
    fragment = canonical(tmp/'fragment.json', {'schema': memo_schema, 'files': {name: [second_stamp, second_digest]}})
    db = tmp/'cache.sqlite'
    index = state.StatHashIndex(db, [base, fragment])
    assert index.get(name, first_stamp) is None and index.get(name, second_stamp) == second_digest
    assert index.connection.execute('PRAGMA cache_size').fetchone()[0] == -2048
    assert index.connection.execute('PRAGMA mmap_size').fetchone()[0] == 0
    assert index.connection.execute('PRAGMA temp_store').fetchone()[0] == 1
    record('later fragment wins; SQLite page cache/mmap/temp settings bounded')
    for position in range(5):
        altered = second_stamp.copy()
        altered[position] += 1
        assert index.get(name, altered) is None
    record('each of five independent stat-field changes misses')
    index.put(name, first_stamp, first_digest)
    index.commit()
    index.connection.close()
    index = state.StatHashIndex(db, [base, fragment])
    assert index.summary['reused_existing_index'] is True
    assert index.get(name, first_stamp) == first_digest
    record('completed index reuse preserves newly measured entries')
    index.connection.close()
    canonical(fragment, {'schema': memo_schema, 'files': {name: [second_stamp, '3' * 64]}})
    index = state.StatHashIndex(db, [base, fragment])
    assert index.summary['reused_existing_index'] is False
    assert index.get(name, second_stamp) == '3' * 64
    record('changed seed content invalidates and rebuilds index')
    index.connection.close()

    empty_memo = canonical(tmp/'empty-memo.json', {'files': {}, 'schema': memo_schema})
    empty_index = state.StatHashIndex(tmp/'empty.sqlite', [empty_memo])
    assert empty_index.summary['indexed_rows'] == 0
    empty_index.connection.close()
    record('empty memo activates a complete empty index')

    duplicate_memo = tmp/'duplicate-memo.json'
    one = json.dumps({name: [first_stamp, first_digest]}, indent=2)
    body = '\n'.join('  ' + line for line in one.splitlines()[1:-1])
    duplicate_memo.write_text('{\n  "files": {\n' + body + ',\n' + body + '\n  },\n  "schema": "' + memo_schema + '"\n}\n')
    expect_rejection('duplicate path within one memo rejected', lambda: state.StatHashIndex(tmp/'duplicate.sqlite', [duplicate_memo]))
    for label, memo in [('wrong-schema', {'files': {name: [first_stamp, first_digest]}, 'schema': 'wrong'}),
                        ('bad-stamp', {'files': {name: [[1, 2, 3, 4, True], first_digest]}, 'schema': memo_schema}),
                        ('bad-digest', {'files': {name: [first_stamp, 'x' * 64]}, 'schema': memo_schema})]:
        bad = canonical(tmp/(label + '.json'), memo)
        expect_rejection(label + ' rejected before activation', lambda bad=bad, label=label: state.StatHashIndex(tmp/(label + '.sqlite'), [bad]))
        assert not (tmp/(label + '.sqlite')).exists()

    lru_index = state.StatHashIndex(tmp/'lru.sqlite', [])
    driver.HASH_INDEX = lru_index
    driver.HASH_LIMIT = 3
    driver.HASHES.clear()
    tiny_files = []
    for n in range(10):
        path = tmp/('small-' + str(n))
        path.write_bytes(('fixture-' + str(n)).encode())
        tiny_files.append(path)
        assert driver.sha(path) == hashlib.sha256(path.read_bytes()).hexdigest()
        assert len(driver.HASHES) <= 3
    driver.HASHES.clear()
    assert driver.sha(tiny_files[0]) == hashlib.sha256(tiny_files[0].read_bytes()).hexdigest()
    old_stat = tiny_files[0].stat()
    tiny_files[0].write_bytes(b'rewritten')
    os.utime(tiny_files[0], ns=(old_stat.st_atime_ns, old_stat.st_mtime_ns + 1000000))
    assert driver.sha(tiny_files[0]) == hashlib.sha256(b'rewritten').hexdigest()
    assert len(driver.HASHES) <= 3
    lru_index.commit()
    lru_index.connection.close()
    driver.HASH_INDEX = None
    record('bounded driver LRU eviction/database lookup/content-change behavior')

    # Exercise semantic validation with tiny separately pinned fixtures. This
    # does not alter the production helper or its real pinned constants.
    original_sha, original_count = state.QUALIFICATION_SHA, state.MODULE_COUNT
    fixture = {'schema': 'jain-1d3d-private-dependency-qualification/v1',
               'compiler_sha256': state.COMPILER_SHA, 'external_missing': [],
               'modules': {'A.Valid': {'source_sha256': '1' * 64,
                                      'outputs': {s: {'sha256': '2' * 64} for s in state.SUFFIXES}}}}
    try:
        path = canonical(tmp/'qualification-fixture.json', fixture)
        state.QUALIFICATION_SHA, state.MODULE_COUNT = state.file_digest(path), 1
        compact, stats = state.qualification(path)
        assert len(compact) == 1 and len(compact['A.Valid'][1]) == 6
        record('qualification retains exactly one source and six ordered output digests')
        fixture['modules']['A.Valid']['outputs'].pop('.ir.sig')
        canonical(path, fixture)
        state.QUALIFICATION_SHA = state.file_digest(path)
        expect_rejection('missing sixth artifact rejected', lambda: state.qualification(path))
        fixture['modules']['A.Valid']['outputs']['.ir.sig'] = {'sha256': '2' * 64}
        canonical(path, fixture)
        state.QUALIFICATION_SHA, state.MODULE_COUNT = state.file_digest(path), 2
        expect_rejection('qualification coverage mismatch rejected', lambda: state.qualification(path))
        state.MODULE_COUNT, state.QUALIFICATION_SHA = 1, '0' * 64
        expect_rejection('qualification whole-file SHA mismatch rejected', lambda: state.qualification(path))
    finally:
        state.QUALIFICATION_SHA, state.MODULE_COUNT = original_sha, original_count

    # One streaming pass over the actual authenticated manifest, not an
    # artifact/runtime rehash and not a full JSON load.
    compact, statistics = state.qualification(ROOT/'qualification.json')
    assert len(compact) == 11320 and all(len(row[1]) == 6 for row in compact.values())
    record('actual pinned qualification streams all 11320 unique modules and 67920 output digests')
    actual = {'file_bytes': (ROOT/'qualification.json').stat().st_size,
              'file_sha256': statistics['file_sha256'], 'modules': len(compact),
              'output_digest_count': sum(len(row[1]) for row in compact.values())}

after = {str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in bound_sources}
assert before == after, 'Candidate source changed during independent checks'
report = {'result': 'PASS_BOUNDED_STARTUP_STATE_CHECKS_ONLY', 'source_sha256': after,
          'checks': checks, 'check_count': len(checks), 'actual_qualification': actual,
          'address_space_limit_mib': 256,
          'peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
          'compiler_invoked': False, 'driver_main_invoked': False,
          'actual_memo_database_modified': False, 'artifact_or_runtime_rehash': False}
output = ROOT/'streaming-startup-independent-checks.json'
output.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
