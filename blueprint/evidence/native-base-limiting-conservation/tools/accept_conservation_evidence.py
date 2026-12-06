#!/usr/bin/env python3
"""Prepare an unaccepted review bundle from the complete conservation CI artifact.

No network, Lean, build, Git write, repository edit, or status change is performed.
The caller supplies raw JSON obtained from authenticated GitHub API calls and the
downloaded artifact. This offline helper checks their cross-links and the ZIP's
provider digest; it cannot establish where an arbitrary JSON file was obtained.
Both root and independent review remain required. Every emitted acceptance record
has accepted=false and review_acceptance={root:false, independent:false}.

Use fresh scratch directories for --extracted-directory and --output-directory.
Only files listed in acceptance.json:evidence_files belong in the proposed repo
evidence directory; the separately extracted artifact must not be copied there.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
WORKFLOW_COMMIT = '5319684cbfc11e3a63c612e1a8a5dd19be8e2807'
WORKFLOW_TREE = '85ffb582b8caa471ab3e13b25f9e9ac27d99b7fb'
WORKFLOW_PATH = '.github/workflows/base-conservation-validation.yml'
BRANCH = 'codex/base-conservation-verification-20261206-33b22'
HELPER_PREFIX = '.github/scripts/base-conservation/'
EVIDENCE_PREFIX = 'blueprint/evidence/native-base-limiting-conservation/'
SOURCE_HEAD = '1cabafaff1e8a0c9833e419511dd08a774218a27'
IMPLEMENTATION_DIGEST = 'f04732fe70046d9fe18e126d1044e2930eceb9e45acf3662b14b73562f229a0a'
LOGICAL_REPO = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
MAX_PAYLOAD = 512 * 1024 * 1024
MAX_ZIP = MAX_PAYLOAD + 64 * 1024 * 1024
MAX_MEMBERS = 100000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), 'Expected a regular file: ' + str(path))
    before = path.stat()
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(block)
    after = path.stat()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(signature(before) == signature(after), 'File changed while hashing: ' + str(path))
    return digest.hexdigest()


def load_json(path):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, 'Duplicate JSON key: ' + key)
            value[key] = item
        return value
    def invalid(value):
        raise ValueError('Non-finite JSON value: ' + value)
    return json.loads(Path(path).read_text(), object_pairs_hook=unique, parse_constant=invalid)


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def git(repo, *args, binary=False):
    env = {**os.environ, 'GIT_OPTIONAL_LOCKS': '0', 'GIT_NO_LAZY_FETCH': '1'}
    return subprocess.check_output(['git', '-C', str(repo), *args], env=env,
                                   text=not binary, stderr=subprocess.PIPE)


def git_identity(repo):
    lines = git(repo, 'rev-parse', '--show-toplevel', 'HEAD', 'HEAD^{tree}').splitlines()
    require(len(lines) == 3 and Path(lines[0]).resolve() == repo.resolve(), 'Wrong Git worktree root')
    return {'head': lines[1], 'tree': lines[2]}


def positive_id(value, label):
    require(re.fullmatch(r'[1-9][0-9]*', str(value)) is not None, 'Invalid ' + label)
    return str(value)


def api_time(value):
    return datetime.fromisoformat(value.replace('Z', '+00:00')).timestamp()


def authenticate_metadata(run, jobs_record, artifacts_record, run_id, attempt, artifact_id, workflow):
    run_id, attempt, artifact_id = (positive_id(run_id, 'run ID'), positive_id(attempt, 'run attempt'),
                                    positive_id(artifact_id, 'artifact ID'))
    api_root = 'https://api.github.com/repos/' + REPOSITORY
    html_root = 'https://github.com/' + REPOSITORY
    require(str(run['id']) == run_id and str(run['run_attempt']) == attempt
            and run['head_sha'] == WORKFLOW_COMMIT and run['head_branch'] == BRANCH
            and run['head_commit']['id'] == WORKFLOW_COMMIT and run['head_commit']['tree_id'] == WORKFLOW_TREE
            and run['path'] == WORKFLOW_PATH and run['event'] == 'push'
            and run['status'] == 'completed' and run['conclusion'] == 'success',
            'Run is not the successful, exact reviewed workflow execution')
    for key in ('repository', 'head_repository'):
        require(run[key]['id'] == REPOSITORY_ID and run[key]['full_name'] == REPOSITORY,
                'Run belongs to another repository/fork')
    require(run['url'] == api_root + '/actions/runs/' + run_id
            and run['html_url'] == html_root + '/actions/runs/' + run_id, 'Run provider URLs differ')
    jobs = jobs_record.get('jobs', [jobs_record])
    require(jobs_record.get('total_count', len(jobs)) == len(jobs), 'Incomplete jobs pagination')
    selected = [j for j in jobs if j['name'] == 'conservation' and str(j['run_attempt']) == attempt]
    require(len(selected) == 1, 'Expected exactly one conservation job for this attempt')
    job = selected[0]
    job_id = positive_id(job['id'], 'job ID')
    require(str(job['run_id']) == run_id and job['head_sha'] == WORKFLOW_COMMIT
            and job['head_branch'] == BRANCH and job['status'] == 'completed' and job['conclusion'] == 'success'
            and job['url'] == api_root + '/actions/jobs/' + job_id
            and job['run_url'] == run['url'] and job['html_url'] == run['html_url'] + '/job/' + job_id,
            'Job is not the successful authenticated run/attempt')
    require('ubuntu-24.04' in job['labels'] and job['runner_group_name'] == 'GitHub Actions',
            'Unexpected runner class')
    required_steps = re.findall(r'^      - name: (.+)$', workflow, re.M)
    required_steps = [name for name in required_steps if not name.startswith('Save a new checkpoint ')]
    require('Run the sole bounded CI queue and all eleven fresh strict checks' in required_steps
            and 'Upload complete candidate proof evidence' in required_steps, 'Wrong reviewed workflow gate')
    steps = {}
    for step in job['steps']:
        require(step['name'] not in steps, 'Duplicate provider job step')
        steps[step['name']] = step
    for name in required_steps:
        require(name in steps and steps[name]['status'] == 'completed' and steps[name]['conclusion'] == 'success',
                'Required workflow step did not succeed: ' + name)
    artifacts = artifacts_record.get('artifacts', [artifacts_record])
    selected = [a for a in artifacts if str(a['id']) == artifact_id]
    require(len(selected) == 1, 'Missing or duplicate externally selected artifact')
    artifact = selected[0]
    require(artifact['name'] == 'conservation-proof-evidence-' + run_id + '-' + attempt
            and artifact['expired'] is False
            and artifact['url'] == api_root + '/actions/artifacts/' + artifact_id
            and artifact['archive_download_url'] == artifact['url'] + '/zip',
            'Artifact is not the separate complete candidate')
    linkage = artifact['workflow_run']
    require(str(linkage['id']) == run_id and linkage['repository_id'] == REPOSITORY_ID
            and linkage['head_repository_id'] == REPOSITORY_ID and linkage['head_branch'] == BRANCH
            and linkage['head_sha'] == WORKFLOW_COMMIT, 'Artifact provider linkage differs')
    require(re.fullmatch(r'sha256:[0-9a-f]{64}', artifact['digest'])
            and type(artifact['size_in_bytes']) is int and 0 < artifact['size_in_bytes'] <= MAX_ZIP,
            'Provider artifact lacks a bounded SHA-256 identity')
    require(api_time(job['started_at']) <= api_time(artifact['created_at']) <= api_time(job['completed_at']) + 2,
            'Artifact creation lies outside this job')
    return job, artifact, required_steps


def inspect_zip(path):
    require(path.stat().st_size <= MAX_ZIP, 'Compressed artifact exceeds fixed bound')
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(0 < len(infos) <= MAX_MEMBERS, 'Invalid artifact member count')
        seen, files, total = set(), set(), 0
        for info in infos:
            raw = info.filename
            require(info.orig_filename == raw, 'ZIP member contains a truncated/NUL filename')
            name = raw[:-1] if info.is_dir() else raw
            relative = PurePosixPath(name)
            require(name and '\\' not in name and '\x00' not in name and ':' not in name
                    and not relative.is_absolute() and relative.as_posix() == name
                    and all(part not in {'.', '..'} for part in relative.parts), 'Unsafe ZIP member: ' + repr(raw))
            require(name not in seen, 'Duplicate ZIP member: ' + name)
            seen.add(name)
            mode = stat.S_IFMT(info.external_attr >> 16)
            require(mode in ({0, stat.S_IFDIR} if info.is_dir() else {0, stat.S_IFREG}),
                    'Symlink or special file in ZIP: ' + name)
            require(not (info.flag_bits & 1) and info.compress_type in {zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED},
                    'Encrypted or unsupported ZIP member')
            if info.is_dir():
                require(info.file_size == 0, 'Nonempty ZIP directory')
            else:
                files.add(name)
                total += info.file_size
                require(total <= MAX_PAYLOAD, 'Uncompressed artifact exceeds fixed bound')
        require('manifest.json' in files, 'Missing root candidate manifest')
        for name in seen:
            require(not any(parent.as_posix() in files for parent in PurePosixPath(name).parents
                            if parent.as_posix() != '.'), 'ZIP file/directory collision')
        return {'member_count': len(infos), 'file_count': len(files), 'uncompressed_bytes': total}


def extract_zip(path, destination, expected_sha):
    inventory = inspect_zip(path)
    require(not destination.exists(), 'Refuse an existing extraction directory')
    destination.mkdir(parents=True)
    copied = 0
    with zipfile.ZipFile(path) as archive:
        for info in archive.infolist():
            target = destination.joinpath(*PurePosixPath(info.filename).parts)
            if info.is_dir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            written = 0
            with archive.open(info) as source, target.open('xb') as output:
                for block in iter(lambda: source.read(1024 * 1024), b''):
                    written += len(block)
                    copied += len(block)
                    require(written <= info.file_size and copied <= MAX_PAYLOAD, 'ZIP stream exceeds declared bound')
                    output.write(block)
            require(written == info.file_size, 'ZIP member was truncated')
    require(copied == inventory['uncompressed_bytes'] and sha(path) == expected_sha,
            'ZIP content or identity changed around extraction')
    return inventory


def helper_comparison(ci_repo, extracted):
    identity = git_identity(ci_repo)
    require(identity['tree'] == WORKFLOW_TREE, 'CI checkout is not the reviewed workflow tree')
    paths = git(ci_repo, 'ls-tree', '-r', '--name-only', 'HEAD', '--', HELPER_PREFIX, WORKFLOW_PATH).splitlines()
    expected = {}
    for path in paths:
        if path == WORKFLOW_PATH:
            target = 'helpers/base-conservation-validation.yml'
        elif Path(path).suffix in {'.py', '.json', '.txt'} and Path(path).parent.as_posix() == HELPER_PREFIX[:-1]:
            target = 'helpers/' + Path(path).name
        else:
            continue
        blob = git(ci_repo, 'show', 'HEAD:' + path, binary=True)
        digest = hashlib.sha256(blob).hexdigest()
        require(sha(ci_repo / path) == digest, 'Local reviewed helper has uncommitted changes: ' + path)
        if extracted is not None:
            require(sha(extracted / target) == digest, 'Packaged helper/workflow differs from reviewed tree: ' + path)
        expected[target] = {'repository_path': path, 'sha256': digest, 'bytes': len(blob)}
    require('helpers/verify_candidate_evidence.py' in expected and len(expected) == 13,
            'Unexpected reviewed helper inventory')
    if extracted is not None:
        actual = {p.relative_to(extracted).as_posix() for p in (extracted / 'helpers').iterdir() if p.is_file()}
        require(actual == set(expected), 'Missing or extra packaged helpers')
    require(git_identity(ci_repo) == identity, 'Reviewed CI checkout changed during comparison')
    return {'status': 'pass', 'published_workflow_commit': WORKFLOW_COMMIT, 'published_workflow_tree': WORKFLOW_TREE,
            'local_checkout_commit': identity['head'], 'files': expected}


def compare_sources(proof_repo, extracted, integration_base):
    require(re.fullmatch(r'[0-9a-f]{40}', integration_base), 'Invalid integration base')
    identity = git_identity(proof_repo)
    require(git(proof_repo, 'rev-parse', integration_base + '^{commit}').strip() == integration_base,
            'Integration base is not the exact requested commit')
    git(proof_repo, 'merge-base', '--is-ancestor', integration_base, identity['head'])
    dag = load_json(extracted / 'run/full-source-dag-before.json')
    manifest = load_json(extracted / 'manifest.json')
    project = {node['source'][len(LOGICAL_REPO) + 1:]: node['source_sha256']
               for node in dag['modules'].values() if node['root'] == LOGICAL_REPO}
    configs = {path[len(LOGICAL_REPO) + 1:]: value for path, value in dag['root_configuration'].items()}
    require(len(project) == 3316 and set(configs) == {'lean-toolchain', 'lake-manifest.json', 'lakefile.toml'},
            'Unexpected final source comparison scope')
    expected = {**project, **configs}
    def snapshot():
        actual = {}
        for relative in expected:
            path = proof_repo / relative
            require(path.resolve() == proof_repo.resolve() / relative, 'Symlink in final source path')
            actual[relative] = sha(path)
        return actual
    require(snapshot() == expected, 'Final project source/configuration differs from verified source DAG')
    # Exact project source bytes preserve every import. Also reject newly added
    # project paths that would shadow a formerly external or built-in import.
    shadow_names = {name for name, node in dag['modules'].items() if node['root'] != LOGICAL_REPO}
    shadow_names.update(d for node in dag['modules'].values() for d in node['imports'] if d not in dag['modules'])
    for name in shadow_names:
        path = proof_repo.joinpath(*name.split('.')).with_suffix('.lean')
        require(not path.exists() and not path.is_symlink(), 'New project source shadows an external/built-in import: ' + name)
    require(not (proof_repo / 'lakefile.lean').exists(), 'Unexpected alternate root Lake configuration')
    git(proof_repo, 'diff', '--exit-code', 'HEAD', '--', *sorted(expected))
    require(git_identity(proof_repo) == identity and snapshot() == expected, 'Final source checkout changed during comparison')
    bootstrap = load_json(extracted / 'bootstrap/provenance.json')
    return {'status': 'pass', 'final_checkout': str(proof_repo.resolve()), 'final_checkout_head': identity['head'],
            'final_checkout_tree': identity['tree'], 'integration_base_sha': integration_base,
            'project_source_count': len(project), 'project_source_sha256': project,
            'root_configuration_sha256': configs, 'source_dag_sha256': manifest['source_dag_sha256'],
            'project_shadow_paths_checked': len(shadow_names),
            'external_source_validation': {
                'scope': 'Pinned CI bootstrap source/configuration provenance and package Git identities, with '
                         'the final root manifest unchanged. External source files and compiler outputs were '
                         'not rehashed in the final local checkout; no local external kernel replay is claimed.',
                'external_module_count': 8292, 'packages': bootstrap['packages'],
                'package_configuration_sha256': {root: values for root, values in dag['package_configuration'].items()
                                                 if root != LOGICAL_REPO},
                'external_artifact_inventory_sha256': bootstrap['external_artifact_inventory_sha256']}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('run-json', 'jobs-json', 'artifacts-json', 'artifact-zip', 'ci-checkout', 'proof-checkout',
                 'extracted-directory', 'output-directory'):
        parser.add_argument('--' + name, required=True, type=Path)
    for name in ('run-id', 'run-attempt', 'artifact-id', 'integration-base'):
        parser.add_argument('--' + name, required=True)
    args = parser.parse_args()
    for destination in (args.extracted_directory, args.output_directory):
        require(not destination.exists() and not destination.is_symlink(), 'Use a fresh scratch output path')
    proof_repo, ci_repo = args.proof_checkout.resolve(), args.ci_checkout.resolve()
    extracted, output = args.extracted_directory.resolve(), args.output_directory.resolve()
    for destination in (extracted, output):
        require(not destination.exists() and not destination.is_symlink(), 'Use a fresh scratch output path')
        require(not destination.is_relative_to(proof_repo) and not destination.is_relative_to(ci_repo),
                'Refuse to write an extraction/review bundle inside a Git worktree')
    require(not output.is_relative_to(extracted) and not extracted.is_relative_to(output), 'Output directories must be disjoint')
    preflight_helpers = helper_comparison(ci_repo, None)
    workflow = (ci_repo / WORKFLOW_PATH).read_text()
    raw_paths = {'provider-run.json': args.run_json, 'provider-jobs.json': args.jobs_json,
                 'provider-artifacts.json': args.artifacts_json}
    raw_hashes = {name: sha(path) for name, path in raw_paths.items()}
    run, jobs, artifacts = (load_json(args.run_json), load_json(args.jobs_json), load_json(args.artifacts_json))
    job, artifact, steps = authenticate_metadata(run, jobs, artifacts, args.run_id, args.run_attempt, args.artifact_id, workflow)
    zip_sha = sha(args.artifact_zip)
    require(artifact['digest'] == 'sha256:' + zip_sha and args.artifact_zip.stat().st_size == artifact['size_in_bytes'],
            'Downloaded whole ZIP does not match the provider digest/size')
    zip_inventory = extract_zip(args.artifact_zip, extracted, zip_sha)
    helpers = helper_comparison(ci_repo, extracted)
    require(helpers == preflight_helpers, 'Reviewed helper tree changed during extraction')
    verifier = ci_repo / HELPER_PREFIX / 'verify_candidate_evidence.py'
    command = [sys.executable, '-I', str(verifier), str(extracted), '--run-id', str(run['id']),
               '--run-attempt', str(run['run_attempt']), '--workflow-commit', WORKFLOW_COMMIT]
    result = subprocess.run(command, capture_output=True, text=True, timeout=600)
    require(result.returncode == 0, 'Independent candidate verifier rejected evidence: ' + result.stderr[-4000:])
    candidate = json.loads(result.stdout)
    require(candidate['verification_status'] == 'candidate-pass' and candidate['accepted'] is False,
            'Unexpected candidate-verifier result')
    driver = load_json(extracted / 'run/ci-run.json')
    require(api_time(job['started_at']) - 2 <= driver['started_unix_time'] <= driver['finished_unix_time']
            <= api_time(job['completed_at']) + 2, 'Driver time window is outside the provider job')
    source_validation = compare_sources(proof_repo, extracted, args.integration_base)
    manifest = load_json(extracted / 'manifest.json')
    spec = load_json(extracted / 'helpers/expected-sources.json')
    provider = {'status': 'pass', 'repository': REPOSITORY, 'repository_id': REPOSITORY_ID,
                'run_id': str(run['id']), 'run_attempt': str(run['run_attempt']), 'job_id': str(job['id']),
                'workflow_commit': WORKFLOW_COMMIT, 'workflow_tree': WORKFLOW_TREE,
                'artifact_id': str(artifact['id']), 'artifact_name': artifact['name'], 'artifact_sha256': zip_sha,
                'artifact_zip_bytes': artifact['size_in_bytes'], 'artifact_inventory': zip_inventory,
                'run_url': run['html_url'], 'run_api_url': run['url'], 'job_url': job['html_url'],
                'job_api_url': job['url'], 'artifact_api_url': artifact['url'],
                'artifact_download_api_url': artifact['archive_download_url'],
                'required_successful_steps': steps, 'raw_record_sha256': raw_hashes,
                'raw_record_origin': 'Caller supplied raw records from authenticated GitHub API retrieval. '
                    'This offline helper checks provider metadata consistency and digest binding; reviewers '
                    'must separately confirm the retrieval provenance.',
                'whole_zip_digest_checked_before_and_after_extraction': True}
    evidence = {'provider-authentication.json': provider, 'candidate-verifier-result.json': candidate,
                'workflow-helper-comparison.json': helpers, 'source-comparison.json': source_validation,
                'candidate-manifest.json': manifest,
                'source-dag-reference.json': {
                    'proof_source_commit': SOURCE_HEAD, 'workflow_commit': WORKFLOW_COMMIT,
                    'artifact_id': str(artifact['id']), 'artifact_sha256': zip_sha,
                    'artifact_members': {name: manifest['files'][name] for name in (
                        'run/full-source-dag-before.json', 'run/full-source-dag-after.json',
                        'complete-artifact-inventory.json', 'bootstrap/external-artifacts.json')},
                    'source_dag_sha256': candidate['source_dag_sha256'], 'counts': candidate['counts'],
                    'complete_artifact_retention': 'Full DAGs, all raw project receipts/logs and the 21 six-part '
                        'output sets remain in the authenticated ZIP and its separately extracted directory. '
                        'This compact review bundle preserves their provider/member digests; it is not a copy '
                        'of every artifact payload.'}}
    output.mkdir(parents=True)
    for name, value in evidence.items():
        write_json(output / name, value)
    for name, path in raw_paths.items():
        require(sha(path) == raw_hashes[name], 'Raw provider record changed during verification')
        shutil.copyfile(path, output / name)
        require(sha(output / name) == raw_hashes[name], 'Raw provider record copy differs')
    shutil.copyfile(Path(__file__), output / 'acceptance-helper.py')
    evidence_files = {EVIDENCE_PREFIX + path.name: sha(path) for path in sorted(output.iterdir())}
    acceptance = {'schema': 'gexahedron.base-conservation-accepted-integration/v1', 'accepted': False,
                  'review_acceptance': {'root': False, 'independent': False},
                  'integration_base_sha': args.integration_base, 'proof_source_commit': SOURCE_HEAD,
                  'implementation_digest': IMPLEMENTATION_DIGEST,
                  'owned_source_sha256': {path: value for path, value in spec['files'].items() if path.endswith('.lean')},
                  'source_validation': source_validation, 'candidate_verification': candidate,
                  'provider_authentication': provider, 'evidence_files': evidence_files,
                  'prepared_at_utc': datetime.now(timezone.utc).isoformat(),
                  'acceptance_helper_sha256': sha(Path(__file__)),
                  'pending_review': 'Root and an independent reviewer must authenticate the retrieval, '
                    'assess this bundle and final mathematical scope, and explicitly record both reviews '
                    'before any accepted=true record or action status update. This helper never does so.'}
    write_json(output / 'acceptance.json', acceptance)
    print(json.dumps({'status': 'review-candidate-prepared', 'accepted': False,
                      'acceptance_path': str(output / 'acceptance.json'),
                      'acceptance_sha256': sha(output / 'acceptance.json'),
                      'evidence_file_count': len(evidence_files), 'candidate_verification': candidate}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
