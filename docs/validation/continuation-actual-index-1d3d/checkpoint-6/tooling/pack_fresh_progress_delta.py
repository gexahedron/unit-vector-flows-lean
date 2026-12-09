#!/usr/bin/env python3
"""Preserve new strict diagnostic outputs without duplicating checkpoint 5."""
import collections
import fcntl
import gzip
import hashlib
import io
import json
import pathlib
import subprocess
import tarfile
import time

B = pathlib.Path('/home/agent/jain-1d3d/build')
R = pathlib.Path('/home/agent/jain-1d3d/main-repo')
N = B / 'namespace'
BASE = B / 'portable-progress/fresh-progress-106.tar.gz'
BASE_SHA = '33460c985391bbb38618510bc58891c8f2fe87c8259ea6fa5c9de89809547b95'
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SUFFIXES = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')


def digest(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def serialized(value):
    return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()


def main():
    with (B / 'compile.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        assert digest(BASE) == BASE_SHA
        with tarfile.open(BASE, 'r|gz') as tar:
            first = next(iter(tar))
            assert first.name == 'manifest.json' and first.isfile()
            base_bytes = tar.extractfile(first).read()
        base = json.loads(base_bytes)
        assert base['schema'] == 'jain-source-bound-fresh-progress/v1'
        assert base['passed_module_count'] == 106
        out = B / 'portable-progress-delta-1'
        out.mkdir(exist_ok=False)
        archive = out / 'fresh-progress-delta-1.tar.gz'
        members, modules, all_receipts = {}, {}, []

        def add(name, path, expected=None, kind='metadata'):
            path = pathlib.Path(path)
            value = digest(path)
            assert expected is None or value == expected, (name, 'hash mismatch')
            assert name not in members and not name.startswith('/') and '..' not in pathlib.PurePosixPath(name).parts
            members[name] = {'path': path, 'bytes': path.stat().st_size,
                             'sha256': value, 'kind': kind}

        for path in sorted((B / 'receipts').glob('*.json')):
            row = json.loads(path.read_bytes())
            all_receipts.append(row)
            if row['status'] != 'passed':
                continue
            module = row['module']
            outputs = {str(pathlib.Path(p).relative_to(N)): h
                       for p, h in row['outputs_sha256'].items()}
            old = base['passed_modules'].get(module)
            if old and old['source_sha256'] == row['source_sha256'] and old['outputs'] == outputs:
                continue
            assert row['exit_code'] == 0 and row['inputs_stable']
            assert row['compiler_sha256'] == COMPILER_SHA
            assert '-DwarningAsError=true' in row['command']
            assert row['command'][0] == base['original_runtime'] + '/bin/lean'
            expected_names = {module.replace('.', '/') + suffix for suffix in SUFFIXES}
            assert set(outputs) == expected_names, module
            source = R / pathlib.Path(*module.split('.')).with_suffix('.lean')
            add('sources/' + str(source.relative_to(R)), source, row['source_sha256'], 'compiled-source')
            add('receipts/' + path.name, path, kind='completed-receipt')
            add('logs/' + module + '.log', B / 'logs' / (module + '.log'), row['log_sha256'], 'completed-log')
            for original, expected in row['imports_sha256'].items():
                assert digest(original) == expected, ('import mismatch', module, original)
            for relative, expected in outputs.items():
                add('outputs/' + relative, N / relative, expected, 'fresh-compiler-output')
            modules[module] = {'source_sha256': row['source_sha256'], 'receipt': 'receipts/' + path.name,
                               'outputs': outputs, 'original_source_commit': row['source_commit'],
                               'supersedes_checkpoint_5_output': old is not None}
        assert modules, 'No new current-source diagnostic outputs to preserve'
        qualification = {}
        for name in ('qualification.json', 'runtime-qualification.json'):
            current = digest(B / name)
            expected = base['files']['metadata/' + name]['sha256']
            assert current == expected, ('baseline changed; explicit qualification delta required', name)
            qualification[name] = current
        configuration = {}
        for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
            current = digest(R / name)
            expected = base['files']['configuration/' + name]['sha256']
            assert current == expected, ('configuration changed', name)
            configuration[name] = current
        add('tooling/pack_fresh_progress_delta.py', pathlib.Path(__file__), kind='diagnostic-tooling')
        manifest = {'schema': 'jain-source-bound-fresh-progress-delta/v1', 'created_unix': time.time(),
                    'acceptance': 'none; strict compiler progress only, common fresh owned gate and exhaustive audit pending',
                    'base_archive_sha256': BASE_SHA,
                    'base_manifest_sha256': hashlib.sha256(base_bytes).hexdigest(),
                    'baseline_qualification_sha256': qualification,
                    'configuration_sha256': configuration, 'compiler_sha256': COMPILER_SHA,
                    'original_repo': str(R), 'original_namespace': str(N),
                    'original_runtime': base['original_runtime'],
                    'source_commit_at_pack': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=R, text=True).strip(),
                    'passed_modules': modules, 'passed_module_count': len(modules),
                    'owned_diagnostic_passes': [m for m in modules if '.ContinuationActualIndexAttachment.' in m],
                    'current_receipt_status_counts': dict(collections.Counter(x['status'] for x in all_receipts)),
                    'fresh_artifact_count': sum(x['kind'] == 'fresh-compiler-output' for x in members.values()),
                    'fresh_artifact_bytes': sum(x['bytes'] for x in members.values() if x['kind'] == 'fresh-compiler-output'),
                    'replay_rule': 'Requires the verified checkpoint-5 base archive and the same independently qualified source/runtime/external baseline. Verify every member, current compiler/configuration, module source and every relocated direct-import artifact against its receipt. Admit fresh imported producers before their dependents, and never overwrite different existing bytes. Neither base nor delta substitutes for the fresh owned-root acceptance gate.',
                    'files': {name: {k: v for k, v in row.items() if k != 'path'} for name, row in members.items()}}
        raw_manifest = serialized(manifest)

        def header(name, size):
            item = tarfile.TarInfo(name)
            item.size, item.mtime, item.mode, item.uid, item.gid = size, 0, 0o644, 0, 0
            return item

        with archive.open('xb') as raw:
            with gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0, compresslevel=6) as zipped:
                with tarfile.open(fileobj=zipped, mode='w|') as tar:
                    tar.addfile(header('manifest.json', len(raw_manifest)), io.BytesIO(raw_manifest))
                    for name, row in sorted(members.items()):
                        with row['path'].open('rb') as source:
                            tar.addfile(header(name, row['bytes']), source)
        expected = {'manifest.json': {'bytes': len(raw_manifest), 'sha256': hashlib.sha256(raw_manifest).hexdigest()},
                    **manifest['files']}
        seen = set()
        with tarfile.open(archive, 'r|gz') as tar:
            for item in tar:
                assert item.isfile() and item.name in expected and item.name not in seen
                h = hashlib.sha256()
                stream = tar.extractfile(item)
                for block in iter(lambda: stream.read(1024 * 1024), b''):
                    h.update(block)
                assert item.size == expected[item.name]['bytes'] and h.hexdigest() == expected[item.name]['sha256']
                seen.add(item.name)
        assert seen == set(expected)
        for name, row in members.items():
            assert digest(row['path']) == row['sha256'], ('changed during pack', name)
        for module, row in modules.items():
            receipt = json.loads((B / row['receipt']).read_bytes())
            for path, expected_hash in receipt['imports_sha256'].items():
                assert digest(path) == expected_hash, ('import changed during pack', module, path)
        outer = digest(archive)
        (out / 'fresh-progress-delta-1.manifest.json').write_bytes(raw_manifest)
        (out / 'fresh-progress-delta-1.sha256').write_text(outer + '  ' + archive.name + '\n')
        summary = {'archive': str(archive), 'sha256': outer, 'compressed_bytes': archive.stat().st_size,
                   'verified_archive_members': len(seen), 'new_passed_modules': len(modules),
                   'fresh_artifacts': manifest['fresh_artifact_count'], 'fresh_artifact_bytes': manifest['fresh_artifact_bytes'],
                   'base_archive_sha256': BASE_SHA, 'scope': manifest['acceptance']}
        (out / 'fresh-progress-delta-1.summary.json').write_bytes(serialized(summary))
        print(json.dumps(summary, indent=2), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Refusing optimized Python: snapshot verification uses assertions')
    main()
