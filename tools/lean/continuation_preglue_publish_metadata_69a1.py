#!/usr/bin/env python3
"""Apply the reviewed one-action metadata update, render, and stage bounded outputs.

No network access, Lean invocation, Git write, or repository-ref mutation.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
BRANCH = 'codex/continuation-preglue-publication-69a1-v4'
WORKFLOW = '.github/workflows/continuation-preglue-publication-69a1.yml'
SPEC = 'ci/lean/continuation-preglue-publication-69a1.json'
ACTION = 'continuation-maps--breaking-preglue-closeness'
EVIDENCE = 'blueprint/evidence/continuation-preglue-closeness-69a1/'
PROOF_README = 'docs/validation/continuation-preglue-closeness-69a1/README.md'
GENERATED = ('blueprint/index.html', 'blueprint/dependency_graph.svg',
             'blueprint/archived.html', 'blueprint/bundled.html')
METADATA = ('README.md', 'blueprint/README.md', 'blueprint/coordination.md',
            'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
            'blueprint/evidence/complete-source-audit.json', PROOF_README,
            EVIDENCE + 'acceptance.json')
REPORT = EVIDENCE + 'publication-verification.json'
OUTPUTS = (*METADATA, *GENERATED, REPORT)
SCHEMA = 'continuation-preglue-metadata-publication-69a1/v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def record_bytes(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}


def record(path):
    require(path.is_file() and not path.is_symlink(), 'Nonregular publication file: ' + str(path))
    return record_bytes(path.read_bytes())


def git(repo, *arguments):
    return subprocess.check_output(['git', *arguments], cwd=repo)


def digest(node):
    omitted = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return hashlib.sha256(json.dumps({k: v for k, v in node.items() if k not in omitted},
                                    ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def source_guard(repo, source):
    wanted = {'GITHUB_ACTIONS': 'true', 'GITHUB_REPOSITORY': REPOSITORY,
              'GITHUB_EVENT_NAME': 'push', 'GITHUB_REF': 'refs/heads/' + BRANCH,
              'GITHUB_SHA': source, 'GITHUB_WORKFLOW_SHA': source,
              'GITHUB_WORKFLOW_REF': REPOSITORY + '/' + WORKFLOW + '@refs/heads/' + BRANCH}
    require(all(os.environ.get(k) == v for k, v in wanted.items()), 'Wrong publication producer')
    require(git(repo, 'rev-parse', 'HEAD').decode().strip() == source, 'Publication HEAD moved')
    require(not git(repo, 'diff', '--cached', '--name-only', 'HEAD').strip(), 'Staged mutation')


def inventory(repo, ignored=(), require_git_match=False):
    result = {}
    for row in git(repo, 'ls-files', '--stage', '-z').split(b'\0'):
        if not row:
            continue
        header, raw = row.split(b'\t', 1)
        mode, oid, stage = header.decode().split()
        name = raw.decode()
        require(stage == '0', 'Unmerged source')
        if name in ignored:
            continue
        path = repo / name
        if mode == '120000':
            require(path.is_symlink(), 'Changed symlink mode')
            item = record_bytes(os.fsencode(os.readlink(path)))
        else:
            require(mode in {'100644', '100755'}, 'Unexpected Git mode')
            item = record(path)
            actual = '100755' if path.stat().st_mode & 0o111 else '100644'
            require(actual == mode, 'Changed executable mode')
        item['mode'] = mode
        if require_git_match:
            require(item['git_blob_sha1'] == oid, 'Input differs from Git source: ' + name)
        result[name] = item
    return result


def counts(nodes):
    return {status: sum(n['status'] == status for n in nodes)
            for status in ('proved', 'open', 'conditional')}


def main():
    repo = Path.cwd().resolve()
    source = git(repo, 'rev-parse', 'HEAD').decode().strip()
    source_guard(repo, source)
    spec = json.loads((repo / SPEC).read_text())
    require(spec['schema'] == 'continuation-preglue-publication-inputs-69a1/v1', 'Wrong spec schema')
    require(spec['action'] == ACTION and spec['branch'] == BRANCH, 'Wrong publication scope')
    parents = [line.split()[1] for line in git(repo, 'cat-file', '-p', 'HEAD').decode().splitlines()
               if line.startswith('parent ')]
    require(parents == [spec['base_main'], spec['proof_source']], 'Wrong integration parents')
    before_inventory = inventory(repo, require_git_match=True)
    for name, pin in spec['base_pins'].items():
        actual = before_inventory[name]
        require(all(actual[k] == pin[k] for k in pin), 'Changed current-main input: ' + name)
    for name, sha in spec['source_sha256'].items():
        require(before_inventory[name]['sha256'] == sha, 'Changed accepted Lean source: ' + name)
    for name, sha in spec['controller_pins'].items():
        require(before_inventory[name]['sha256'] == sha, 'Changed pinned build controller: ' + name)
    require(len(spec['source_sha256']) == 17, 'Wrong owned-root inventory')

    def read(name):
        return json.loads((repo / name).read_text())

    original = read('blueprint/milestones.json')
    catalogue_original = read('blueprint/atomic/catalogue.json')
    audit_original = read('blueprint/evidence/complete-source-audit.json')
    graph = copy.deepcopy(original)
    catalogue = copy.deepcopy(catalogue_original)
    audit = copy.deepcopy(audit_original)
    old = next(n for n in original['nodes'] if n['id'] == ACTION)
    target = spec['target']
    require(digest(old) == spec['original_node_sha256'], 'Original action drift')
    require(digest(target) == spec['target_node_sha256'], 'Reviewed target digest mismatch')
    allowed = {'status', 'files', 'evidence', 'conditionalOn'}
    require({k: v for k, v in old.items() if k not in allowed} ==
            {k: v for k, v in target.items() if k not in allowed}, 'Original contract changed')
    require(old['status'] == 'open' and target['status'] == 'conditional', 'Wrong status transition')
    require(target['files'] == old['files'] + list(spec['source_sha256']), 'Changed source citation scope')
    require(next(n for n in catalogue_original['nodes'] if n['id'] == ACTION) == old,
            'Original catalogue mirror differs')
    require(target['conditionalOn'] == spec['acceptance']['conditionalOn'], 'Conditional inputs changed')
    ids = {n['id']: n for n in original['nodes']}
    require(all(ids[x['node']]['status'] == 'open' and x['node'] in old['needs']
                for x in target['conditionalOn']), 'Original conditional input changed')
    require(len(original['nodes']) == spec['before']['nodes'] and
            sum(len(n['needs']) for n in original['nodes']) == spec['before']['edges'] and
            counts(original['nodes']) == spec['before']['statuses'], 'Current graph count mismatch')
    graph['nodes'] = [target if n['id'] == ACTION else n for n in graph['nodes']]
    catalogue['nodes'] = [target if n['id'] == ACTION else n for n in catalogue['nodes']]
    contract = copy.deepcopy(spec['contract'])
    require(contract['nodeSha256'] is None and len(contract['sourceChecks']) == 29,
            'Wrong independently reviewed source-check record')
    contract['nodeSha256'] = digest(target)
    audit['activeContracts'][ACTION] = contract
    for name, sha in spec['source_sha256'].items():
        require(name not in audit['sourceSha256'], 'Owned source already in current audit')
        audit['sourceSha256'][name] = sha
    audit['statusCounts'] = counts(graph['nodes'])
    acceptance = spec['acceptance']
    require(acceptance['integration']['baseMain'] == spec['base_main'], 'Acceptance base mismatch')
    require(acceptance['integration']['after'] == {
        'nodes': len(graph['nodes']), 'edges': sum(len(n['needs']) for n in graph['nodes']),
        **counts(graph['nodes'])}, 'Acceptance counts mismatch')
    audit['continuationPreglueCloseness69a1'] = {
        'action': ACTION, 'statusChange': 'open -> conditional',
        'implementationSourceCommit': acceptance['implementationSourceCommit'],
        'compiledSourceCommit': acceptance['compiledSourceCommit'],
        'integrationBaseCommit': spec['base_main'], 'acceptance': EVIDENCE + 'acceptance.json',
        'acceptanceSha256': record_bytes(encoded(acceptance))['sha256'],
        'evidenceCommit': acceptance['evidence']['commit'],
        'producer': acceptance['producer'], 'freshChecks': acceptance['freshChecks'],
        'exhaustiveAudit': acceptance['exhaustiveAudit'],
        'independentReviews': acceptance['independentReviews'],
        'originalNeeds': old['needs'], 'conditionalOn': target['conditionalOn'],
        'sourceSha256': spec['source_sha256'], 'mathematicalScope': acceptance['mathematicalScope'],
        'originalContractAndPeerGeometryPreserved': True}

    for name, value in [('blueprint/milestones.json', graph),
                        ('blueprint/atomic/catalogue.json', catalogue),
                        ('blueprint/evidence/complete-source-audit.json', audit),
                        (EVIDENCE + 'acceptance.json', acceptance)]:
        (repo / name).parent.mkdir(parents=True, exist_ok=True)
        (repo / name).write_bytes(encoded(value))
    before, after = spec['before'], acceptance['integration']['after']
    readme_paths = ('README.md', 'blueprint/README.md')
    require(set(spec['readme_previous_counts']) == set(readme_paths),
            'Wrong pinned README-count scope')
    new_count = (f"{after['nodes']} actions and {after['edges']} arrows: "
                 f"{after['proved']} Formalized, {after['open']} Open and {after['conditional']} Conditional")
    for name in readme_paths:
        old_count = spec['readme_previous_counts'][name]
        require(isinstance(old_count, str) and
                old_count.startswith(f"{before['nodes']} actions and {before['edges']} arrows: ") and
                old_count.endswith(' Conditional'), 'Invalid pinned README counts')
        path = repo / name
        text = path.read_text()
        require(text.count(old_count) == 1, 'Ambiguous current README counts')
        text = text.replace(old_count, new_count, 1)
        anchor = '\nThe full theorem remains Open.'
        require(anchor in text, 'Missing current README anchor')
        link = ('docs/validation/' if name == 'README.md' else '../docs/validation/') + 'continuation-preglue-closeness-69a1/README.md'
        paragraph = ('\nThe [whole-strip continuation preglue-closeness implication](' + link +
            ') is now **Conditional** for both signs and all nine original paper families. '
            'Residual-window vanishing and complete neck/tail confinement are derived from the '
            'original total-energy limit, retaining the same selected representatives and normalized necks. '
            'Its original broken-convergence and phase-normalization producers remain Open. '
            'This contribution adds no action and leaves Open plus Conditional unchanged.\n')
        path.write_text(text.replace(anchor, paragraph + anchor, 1))
    (repo / PROOF_README).write_text(spec['proof_readme'])
    path = repo / 'blueprint/coordination.md'
    path.write_text(path.read_text() + spec['coordination_append'])

    require({n['id']: n for n in graph['nodes'] if n['id'] != ACTION} ==
            {n['id']: n for n in original['nodes'] if n['id'] != ACTION}, 'Peer active action changed')
    require({n['id']: n for n in catalogue['nodes'] if n['id'] != ACTION} ==
            {n['id']: n for n in catalogue_original['nodes'] if n['id'] != ACTION}, 'Peer catalogue changed')
    require({k: v for k, v in audit['activeContracts'].items() if k != ACTION} ==
            {k: v for k, v in audit_original['activeContracts'].items() if k != ACTION}, 'Peer audit changed')
    require({k: v for k, v in audit['sourceSha256'].items() if k not in spec['source_sha256']} ==
            audit_original['sourceSha256'], 'Existing source hash changed')
    expected_keys = {'activeContracts', 'sourceSha256', 'statusCounts', 'continuationPreglueCloseness69a1'}
    require({k: v for k, v in audit.items() if k not in expected_keys} ==
            {k: v for k, v in audit_original.items() if k not in expected_keys}, 'Unrelated audit metadata changed')
    before_build = inventory(repo, GENERATED)
    require(all(v == before_inventory[k] for k, v in before_build.items() if k not in METADATA),
            'Preparation changed unrelated tracked source')
    packet = repo / '.preglue-publish-69a1'
    packet.mkdir(exist_ok=False)
    with (packet / 'build.log').open('wb') as stream:
        result = subprocess.run(['python3', 'blueprint/build.py'], cwd=repo,
                                stdout=stream, stderr=subprocess.STDOUT)
    require(result.returncode == 0, 'Normal blueprint builder failed; see build.log')
    source_guard(repo, source)
    require(inventory(repo, GENERATED) == before_build, 'Builder changed a non-output input')
    changed = set(git(repo, 'diff', '--name-only', '-z', 'HEAD').decode().split('\0')) - {''}
    require(changed <= set(METADATA + GENERATED), 'Unexpected tracked publication mutation')
    frozen = {name: record(repo / name)['sha256'] for name in spec['frozen_paths']}
    require(all(frozen[name] == spec['base_pins'][name]['sha256'] for name in frozen), 'Frozen geometry changed')
    report = {
        'schema': 'continuation-preglue-publication-verification-69a1/v1', 'status': 'passed',
        'source_commit': source, 'base_main': spec['base_main'], 'action': ACTION,
        'original_node_sha256': digest(old), 'accepted_node_sha256': digest(target),
        'node_fields_changed': sorted(k for k in set(old) | set(target) if old.get(k) != target.get(k)),
        'all_other_active_and_catalogue_records_unchanged': True,
        'all_other_source_audit_records_unchanged': True,
        'source_fingerprints_before': len(audit_original['sourceSha256']),
        'source_fingerprints_after': len(audit['sourceSha256']),
        'source_checks': len(contract['sourceChecks']), 'source_sha256': spec['source_sha256'],
        'counts_before': before, 'counts_after': after, 'frozen_sha256': frozen,
        'readme_previous_counts': spec['readme_previous_counts'],
        'normal_builder_command': ['python3', 'blueprint/build.py'], 'normal_builder_exit_code': 0,
        'non_output_inputs_unchanged_during_builder': True,
        'tracked_sources_checked': len(before_inventory),
        'source_inventory_sha256_before_build': record_bytes(encoded(before_build))['sha256'],
        'build_log': record(packet / 'build.log'),
        'outputs': {name: record(repo / name) for name in METADATA + GENERATED},
        'mathematical_acceptance': EVIDENCE + 'acceptance.json', 'lean_executed': False,
        'network_or_git_write_by_controller': False}
    (repo / REPORT).write_bytes(encoded(report))
    files = {}
    for name in OUTPUTS:
        src = repo / name
        dst = packet / 'generated' / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        files[name] = record(dst)
        require(files[name] == record(src), 'Output changed while copying')
    require(all(r['bytes'] <= 16 * 1024**2 for r in files.values()) and
            sum(r['bytes'] for r in files.values()) <= 64 * 1024**2, 'Publication exceeds bound')
    producer = {k: os.environ[k] for k in ('GITHUB_REPOSITORY', 'GITHUB_RUN_ID',
        'GITHUB_RUN_ATTEMPT', 'GITHUB_EVENT_NAME', 'GITHUB_REF', 'GITHUB_SHA',
        'GITHUB_WORKFLOW_SHA', 'GITHUB_WORKFLOW_REF')}
    manifest = {'schema': SCHEMA, 'status': 'rendered', 'source_commit': source,
                'producer': producer, 'action': ACTION, 'files': files}
    (packet / 'manifest.json').write_bytes(encoded(manifest))
    print('PREGLUE_PUBLICATION_69A1 ' + json.dumps(manifest, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
