#!/usr/bin/env python3
"""Preserve a complete, bounded CI candidate, without granting final acceptance.

This separate format supersedes no historical diagnostic/donor artifact. It is
eligible for a new provider-authenticated independent review after the unavailable
local-output venue was replaced by the same strict hosted compilation gates.
"""
import json
import os
from pathlib import Path
import shutil
import time

from ci_common import BASE, REPO, BUILD, SCRIPTS, SOURCE_HEAD, BINARY_SHA, PARTS
from ci_common import guard, require, sha, check_sources, builder, source_dag, validate_ready
from verify_candidate_evidence import MAX_BYTES, MAX_MEMBERS, EXPECTED_COUNTS, topological, verify


class Candidate:
    def __init__(self):
        guard()
        self.root = BASE / 'ci-proof-evidence'
        require(not self.root.exists(), 'Refuse an earlier candidate output directory')
        self.root.mkdir()
        self.files = {}
        self.bytes = 0
        self.record = {
            'schema': 'gexahedron.base-conservation-proof-evidence/v1',
            'kind': 'separate-complete-ci-verification-candidate',
            'packaging_status': 'invalid', 'verification_status': 'invalid', 'accepted': False,
            'repository': os.environ['GITHUB_REPOSITORY'], 'ref': os.environ['GITHUB_REF'],
            'proof_source_commit': SOURCE_HEAD, 'compiler_sha256': BINARY_SHA,
            'ci_execution': {key: os.environ[key] for key in (
                'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_SHA', 'CONSERVATION_CI_WORKFLOW_SHA')},
            'max_total_bytes': MAX_BYTES, 'started_unix_time': time.time(), 'errors': [],
            'acceptance_rule': 'Candidate only. Authenticate the GitHub run/job/artifact and whole ZIP digest, '
                'compare helpers with the actual workflow commit, independently run the packaged read-only verifier, '
                'then compare the full source/configuration DAG with the final proof checkout and review mathematical scope. '
                'Only that separate review can authorize the two claimed action updates.',
            'historical_formats': 'ci-diagnostics and ci-donor retain their original diagnostic-only/local-adoption '
                'contracts. This artifact neither upgrades nor reinterprets them.',
            'trust_scope': 'Actual current-run six-part outputs for all 21 forced modules; complete source and '
                'artifact hashes plus raw receipts/logs for every project dependency. Pinned public external '
                'cache artifacts are inventoried, not independently kernel-replayed by this exporter.'}

    def reserve(self, size):
        # Reserve manifest headroom as well as payload; the final total is checked
        # exactly. No module, receipt, log, or output part may be silently skipped.
        require(type(size) is int and size >= 0 and self.bytes + size + 8 * 1024 * 1024 <= MAX_BYTES,
                'Complete candidate exceeds its fixed byte budget')
        require(len(self.files) < MAX_MEMBERS - 1, 'Candidate member bound exceeded')

    def copy(self, source, relative, expected_hash=None):
        source = Path(source)
        require(relative not in self.files and source.is_file() and not source.is_symlink(),
                'Missing, duplicate, or non-regular candidate file: ' + str(source))
        value = sha(source)
        size = source.stat().st_size
        require(expected_hash is None or value == expected_hash, 'Candidate source hash differs: ' + str(source))
        self.reserve(size)
        target = self.root / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        require(target.stat().st_size == size and sha(target) == value == sha(source),
                'File changed during candidate copy: ' + str(source))
        self.files[relative] = {'sha256': value, 'bytes': size}
        self.bytes += size
        return relative

    def json(self, relative, value):
        raw = (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
        self.reserve(len(raw))
        require(relative not in self.files, 'Duplicate generated candidate member')
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        self.files[relative] = {'sha256': sha(path), 'bytes': len(raw)}
        self.bytes += len(raw)

    def manifest(self):
        self.record.update(files=self.files, payload_bytes=self.bytes, finished_unix_time=time.time())
        # The manifest cannot contain its own hash. Its exact bytes are covered by
        # the externally authenticated whole ZIP digest; account for its size.
        total = self.bytes
        for _ in range(10):
            self.record['total_artifact_bytes'] = total
            raw = (json.dumps(self.record, indent=2, sort_keys=True) + '\n').encode()
            new_total = self.bytes + len(raw)
            if new_total == total:
                break
            total = new_total
        require(new_total == total and total <= MAX_BYTES, 'Candidate manifest exceeds byte budget')
        (self.root / 'manifest.json').write_bytes(raw)

    def collect(self):
        spec = check_sources()
        run = json.loads((BUILD / 'ci-run.json').read_text())
        require(run.get('status') == 'ci-strict-complete' and run.get('exit_code') == 0,
                'Full driver gate is incomplete; no complete candidate can be exported')
        b = builder()
        nodes = b.closure(spec['targets'])
        affected = b.configure_source_replay(nodes)
        request = json.loads((SCRIPTS / 'export-request.json').read_text())
        require(affected == set(request['excluded_forced_local_modules']) and len(affected) == 14,
                'Recursive source replay scope changed')
        forced = set(spec['targets']) | affected
        project = {name for name, node in nodes.items() if node['root'] == REPO}
        counts = {'closure': len(nodes), 'project': len(project), 'external': len(nodes) - len(project),
                  'strict': len(spec['targets']), 'source_replay': len(affected), 'forced_fresh': len(forced)}
        require(counts == EXPECTED_COUNTS, 'Exact complete closure/scope counts differ')
        dag = source_dag(b, nodes)
        before = BUILD / 'full-source-dag-before.json'
        require(json.loads(before.read_text()) == json.loads((BUILD / 'full-source-dag-after.json').read_text()) == dag,
                'Source DAG changed before candidate collection')
        require(validate_ready(b, nodes) == set(nodes), 'Full dependency-ordered live receipt validation failed')
        replay = b.validate_source_replay_closure(nodes, spec['targets'])
        require(replay == json.loads((BUILD / 'ci-source-replay.json').read_text()),
                'Actual recursive source replay evidence changed')
        self.record.update(implementation_digest=spec['implementation_digest'], counts=counts,
                           strict_targets=spec['targets'], source_replay_modules=sorted(affected),
                           forced_fresh_modules=sorted(forced), source_dag_sha256=sha(before))
        for path in sorted(SCRIPTS.iterdir()):
            if path.is_file() and path.suffix in {'.py', '.json', '.txt'}:
                self.copy(path, 'helpers/' + path.name)
        workflow = SCRIPTS.parents[1] / 'workflows/base-conservation-validation.yml'
        self.copy(workflow, 'helpers/base-conservation-validation.yml')
        for name in ('ci-prepare.json', 'ci-run.json', 'ci-audit.json', 'ci-source-replay.json',
                     'full-source-dag-before.json', 'full-source-dag-after.json', 'ci-cache-pin.json',
                     'disk-preflight.json', 'ci-console.log', 'replay-status.json'):
            self.copy(BUILD / name, 'run/' + name)
        bootstrap = BUILD / 'ci-bootstrap'
        for path in sorted(bootstrap.rglob('*')):
            if path.is_file() and path.suffix in {'.json', '.log', '.txt', '.toml'}:
                self.copy(path, 'bootstrap/' + path.relative_to(bootstrap).as_posix())
        configs = dict(dag['root_configuration'])
        for values in dag['package_configuration'].values():
            configs.update(values)
        configuration_files = {}
        for index, (path, digest) in enumerate(sorted(configs.items())):
            configuration_files[path] = self.copy(path, f'configuration/{index:03d}/' + Path(path).name, digest)
        source_files = {}
        for name in sorted(forced):
            source_files[name] = self.copy(nodes[name]['source'], 'sources/' + name.replace('.', '/') + '.lean',
                                           dag['modules'][name]['source_sha256'])
        self.record.update(configuration_files=configuration_files, source_files=source_files)
        order = topological(dag['modules'])
        inventory = {}
        for name in order:
            node = nodes[name]
            row = {'kind': 'direct-ci-compiler' if name in project else 'pinned-external-cache', 'artifacts': {}}
            for part, path in zip(PARTS, b.outputs(node['output'])):
                require(path.is_file() and not path.is_symlink(), 'Missing or foreign output: ' + str(path))
                record = {'path': str(path), 'sha256': sha(path), 'bytes': path.stat().st_size}
                if name in forced:
                    record['member'] = self.copy(path, 'modules/' + name + '/artifact' + part, record['sha256'])
                row['artifacts'][part] = record
            if name in project:
                receipt = b.RECEIPTS / (name + '.json')
                raw = receipt.read_bytes()
                q = json.loads(raw)
                require(q.get('ciExecution') and not q.get('verificationKind'), 'Indirect or missing CI provenance: ' + name)
                require(q['artifacts'] == {v['path']: v['sha256'] for v in row['artifacts'].values()},
                        'Live artifacts differ from raw compiler receipt: ' + name)
                row['receipt'] = self.copy(receipt, 'project-receipts/' + name + '.json')
                row['receipt_sha256'] = self.files[row['receipt']]['sha256']
                row['log'] = self.copy(b.LOGS / (name + '.log'), 'project-logs/' + name + '.log', q['log_sha256'])
                require(receipt.read_bytes() == raw, 'Raw receipt changed during collection: ' + name)
            inventory[name] = row
        self.json('complete-artifact-inventory.json', {
            'schema': 'gexahedron.base-conservation-complete-artifact-inventory/v1',
            'source_dag_sha256': self.record['source_dag_sha256'],
            'dependency_order': order, 'modules': inventory})
        # These rereads close the live collection window. The separate read-only
        # verifier then reconstructs dependencies/certificates from copied bytes.
        check_sources()
        require(source_dag(b, nodes) == dag and validate_ready(b, nodes) == set(nodes),
                'Sources, configurations, receipts, or outputs changed during collection')
        require(b.validate_source_replay_closure(nodes, spec['targets']) == replay,
                'Recursive replay evidence changed during collection')
        self.record.update(packaging_status='complete', verification_status='candidate-pass')
        self.manifest()
        identity = self.record['ci_execution']
        summary = verify(self.root, identity['GITHUB_RUN_ID'], identity['GITHUB_RUN_ATTEMPT'], identity['GITHUB_SHA'])
        print(json.dumps({'proof_evidence': summary}, indent=2, sort_keys=True))


def main():
    candidate = None
    try:
        candidate = Candidate()
        candidate.collect()
        return 0
    except Exception as error:
        if candidate is not None:
            candidate.record.update(packaging_status='invalid', verification_status='invalid', errors=[str(error)])
            candidate.manifest()
        print(json.dumps({'proof_evidence': 'invalid', 'accepted': False, 'error': str(error)}, sort_keys=True))
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
