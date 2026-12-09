#!/usr/bin/env python3
"""Verify a preserved fresh-root evidence archive without executing its contents.

Usage: python verify_evidence.py evidence.tar.gz [certificate.json]
This validates byte preservation and recorded compiler claims. Mathematical
contract and axiom-output review remain separate tasks.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, sys, tarfile

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def main():
    archive = Path(sys.argv[1])
    if len(sys.argv) > 2:
        certificate = json.loads(Path(sys.argv[2]).read_text())
        require(sha(archive) == certificate['sha256'], 'archive SHA-256 differs')
        require(archive.stat().st_size == certificate['bytes'], 'archive size differs')
    observed, bodies = {}, {}
    with tarfile.open(archive, 'r:gz') as packet:
        for member in packet:
            path = PurePosixPath(member.name)
            require(member.isfile() and not path.is_absolute()
                    and '..' not in path.parts, 'unsafe packet member')
            require(member.name not in observed, 'duplicate packet member')
            stream = packet.extractfile(member)
            digest = hashlib.sha256()
            pieces = [] if member.name.endswith('.json') else None
            size = 0
            while chunk := stream.read(1024 * 1024):
                digest.update(chunk)
                size += len(chunk)
                if pieces is not None:
                    pieces.append(chunk)
            require(size == member.size, 'truncated packet member')
            observed[member.name] = {'sha256': digest.hexdigest(), 'bytes': size}
            if pieces is not None:
                bodies[member.name] = json.loads(b''.join(pieces))
    inventory = bodies['manifest.json']
    require(set(observed) == set(inventory['files']) | {'manifest.json'},
            'packet inventory is not exhaustive')
    for name, metadata in inventory['files'].items():
        require(observed[name] == metadata, 'member differs: ' + name)
    if len(sys.argv) > 2:
        require(observed['manifest.json']['sha256'] == certificate['manifest_sha256'],
                'manifest SHA-256 differs')
    rows = bodies['run/strict-results.json']['records']
    plan = bodies['run/plan.json']
    require(bodies['run/summary.json']['exit_code'] == 0, 'strict run failed')
    require(bodies['run/strict-inherited.json']['inputs_stable'] is True,
            'inherited dependency objects changed during the run')
    require({row['module'] for row in rows} == set(plan['roots'])
            == set(inventory['owned_roots']), 'owned root inventories differ')
    facets = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
    for row in rows:
        module = row['module']
        stem = module.replace('.', '/')
        require(row['status'] == 'passed' and row['exit_code'] == 0
                and row['inputs_stable'] is True, 'unstable or failed root: ' + module)
        require(observed['source/' + stem + '.lean']['sha256']
                == plan['source_sha256'][module] == row['source_sha256'],
                'source binding differs: ' + module)
        require(observed['run/logs/' + module + '.log']['sha256'] == row['log_sha256'],
                'compiler log differs: ' + module)
        require(set(row['outputs_sha256']) == {'strict/' + stem + s for s in facets},
                'six compiler facets missing: ' + module)
        for relative, digest in row['outputs_sha256'].items():
            require(observed['run/' + relative]['sha256'] == digest,
                    'compiler facet differs: ' + relative)
    print(json.dumps({
        'status': 'preserved compiler evidence verified; mathematical review separate',
        'source_commit': inventory['source_commit'],
        'fresh_owned_roots': len(rows),
        'fresh_inherited_prerequisites': inventory['fresh_prerequisite_count'],
        'qualified_cached_dependencies': inventory['inherited_cache_count'],
        'cached_dependency_objects_included': inventory['inherited_cache_objects_included'],
        'archive_sha256': sha(archive),
    }, indent=2))

if __name__ == '__main__':
    main()
