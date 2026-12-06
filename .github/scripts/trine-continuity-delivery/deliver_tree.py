#!/usr/bin/env python3
"""Hosted delivery of pinned reviewed bytes; no Lean execution or merge."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch
import urllib.error
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True
RECONSTRUCTION_SHA = '52ac1b7fe7a30342e1486847c1cad1443a58cfbf77ca0b94589625bcf9a8f1d0'
if hashlib.sha256(Path(__file__).with_name('reconstruct_delivery.py').read_bytes()).hexdigest() != RECONSTRUCTION_SHA:
    raise RuntimeError('Pinned reconstruction source differs before import')
import reconstruct_delivery as reconstruction

STAGE_RECONSTRUCTION_SHA = '25ba12f88aebdc7947101193557ff31db86b8f17aa6ee362ef27a4cbfd90472f'
if hashlib.sha256(Path(__file__).with_name('apply_reviewed_stage.py').read_bytes()).hexdigest() != STAGE_RECONSTRUCTION_SHA:
    raise RuntimeError('Pinned staged reconstruction source differs before import')
import apply_reviewed_stage as staged

REPO = reconstruction.REPOSITORY
REMOTE = 'https://github.com/' + REPO + '.git'
REF = 'refs/heads/' + reconstruction.BRANCH
OLD = reconstruction.PROOF
NEW = '6e1072ef7211ee2e934d9eeeb5aec4a8d9776ddd'
FINAL_TREE = '0253ed91e2e726324944809f04c49dca05228fbb'
FINAL_PARENTS = ['076063ba64213f9aeb92f3bf191a6116cc58a95d', 'bdbf664a9277424ff3720dadd6349fb0d7652449']
STAGE_DESCRIPTORS = ('latest-main-stage.json', 'latest-main-stage3.json')
DELIVERY_BRANCH = 'codex/trine-publication-staging-20261206-ecb52'
BASE_BRANCH = 'codex/base-conservation-verification-20261206-33b22'
HOOK_SHA = '064d059b448c74fa57e385a6a5ce61460c58ae35a0764c6f59798f2e88c9cb2a'


def require(ok, message):
    reconstruction.require(ok, message)


def guard_event():
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and os.environ.get('GITHUB_EVENT_NAME') == 'pull_request'
            and os.environ.get('GITHUB_BASE_REF') == BASE_BRANCH
            and os.environ.get('GITHUB_HEAD_REF') == DELIVERY_BRANCH,
            'Delivery requires its own same-repository hosted pull-request context')
    event = reconstruction.json_read(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
    pr = event['pull_request']
    require(event['action'] == 'labeled' and event['label']['name'] == 'documentation'
            and pr['head']['ref'] == DELIVERY_BRANCH and pr['head']['repo']['full_name'] == REPO
            and pr['base']['ref'] == BASE_BRANCH and pr['base']['repo']['full_name'] == REPO
            and os.environ['GITHUB_REF'] == f'refs/pull/{event["number"]}/merge',
            'Unexpected delivery label or pull-request identity')
    return event


def clean_git_environment():
    env = {key: value for key, value in os.environ.items() if not key.startswith('GIT_')}
    env.update(GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL=os.devnull,
               GIT_TERMINAL_PROMPT='0', GIT_NO_REPLACE_OBJECTS='1',
               GIT_ALLOW_PROTOCOL='https', PYTHONDONTWRITEBYTECODE='1')
    return env


def fetch_artifact(token, destination):
    api = f'https://api.github.com/repos/{REPO}/actions/artifacts/{reconstruction.ARTIFACT}'
    headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
               'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'exact-trine-delivery'}
    with urllib.request.urlopen(urllib.request.Request(api, headers=headers), timeout=60) as response:
        metadata = reconstruction.json_read(response.read(100000))
    require(metadata['id'] == reconstruction.ARTIFACT and not metadata['expired']
            and metadata['name'] == f'trine-native-continuity-v6-evidence-{reconstruction.RUN}-1'
            and metadata['digest'] == 'sha256:' + reconstruction.ZIP_SHA
            and metadata['size_in_bytes'] == reconstruction.ZIP_BYTES
            and metadata['workflow_run']['id'] == reconstruction.RUN
            and metadata['workflow_run']['head_sha'] == reconstruction.HELPER,
            'Live artifact metadata differs from the accepted immutable artifact')
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, response_headers, newurl):
            return None
    opener = urllib.request.build_opener(NoRedirect())
    try:
        opener.open(urllib.request.Request(api + '/zip', headers=headers), timeout=60)
        raise RuntimeError('Expected GitHub signed artifact redirect')
    except urllib.error.HTTPError as error:
        require(error.code in (302, 303), 'Artifact download endpoint did not return its signed redirect')
        location = error.headers.get('Location', '')
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == 'https' and parsed.hostname is not None
            and (parsed.hostname.endswith('.blob.core.windows.net')
                 or parsed.hostname.endswith('.actions.githubusercontent.com'))
            and not parsed.username and not parsed.password and not parsed.fragment,
            'Unexpected signed artifact download host')
    # A new request intentionally carries no GitHub Authorization header.
    digest, size = hashlib.sha256(), 0
    with urllib.request.urlopen(urllib.request.Request(location), timeout=60) as response:
        with destination.open('xb') as output:
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                size += len(block)
                require(size <= reconstruction.ZIP_BYTES, 'Artifact download exceeds pinned size')
                digest.update(block)
                output.write(block)
    require(size == reconstruction.ZIP_BYTES and digest.hexdigest() == reconstruction.ZIP_SHA,
            'Downloaded original ZIP differs')
    return {'artifact_id': metadata['id'], 'archive_sha256': digest.hexdigest(), 'archive_bytes': size}


def main():
    event = guard_event()
    scripts = Path(__file__).resolve().parent
    reconstruction.pinned(scripts / 'reconstruct_delivery.py', RECONSTRUCTION_SHA)
    reconstruction.pinned(scripts / 'apply_reviewed_stage.py', STAGE_RECONSTRUCTION_SHA)
    hook_raw = reconstruction.pinned(scripts / 'pre_push_guard.py', HOOK_SHA)
    automation = scripts.parents[2]
    inputs = automation / '.github/delivery/trine-continuity-v6'
    require(tuple(staged.TRUSTED_DESCRIPTORS) == STAGE_DESCRIPTORS, 'Reviewed stage allowlist differs')
    stage_specs = [reconstruction.json_read(reconstruction.pinned(inputs / name, staged.TRUSTED_DESCRIPTORS[name]))
                   for name in STAGE_DESCRIPTORS]
    prior_commit, prior_tree = reconstruction.FINAL_COMMIT, reconstruction.FINAL_TREE
    for spec in stage_specs:
        require(spec['base_commit'] == prior_commit and spec['base_tree'] == prior_tree,
                'Reviewed integration stages do not form the exact pinned chain')
        prior_commit, prior_tree = spec['expected_commit'], spec['expected_tree']
    require(prior_commit == NEW and prior_tree == FINAL_TREE and stage_specs[-1]['parents'] == FINAL_PARENTS,
            'Final reviewed integration identity differs')
    token = os.environ.pop('GH_TOKEN', '')
    require(token and '\n' not in token and '\r' not in token, 'Missing scoped GitHub job token')
    clean_env = clean_git_environment()
    credential = 'Authorization: Basic ' + base64.b64encode(('x-access-token:' + token).encode()).decode()
    remote_env = {**clean_env, 'GIT_CONFIG_COUNT': '1',
                  'GIT_CONFIG_KEY_0': 'http.https://github.com/gexahedron/unit-vector-flows-lean.git/.extraheader',
                  'GIT_CONFIG_VALUE_0': credential}
    private = Path(tempfile.mkdtemp(prefix='trine-continuity-delivery-', dir=os.environ['RUNNER_TEMP'])).resolve()
    repo = private / 'repo'
    subprocess.run(['git', 'init', '--template=', str(repo)], check=True, env=clean_env,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    def git(*args, data=None, remote=False, env=None):
        result = subprocess.run(['git', '-C', str(repo), *args], input=data, capture_output=True,
                                env=env or (remote_env if remote else clean_env))
        if result.returncode:
            detail = result.stderr.decode(errors='replace').replace(token, '[redacted]').replace(credential, '[redacted]')
            raise RuntimeError('Git delivery operation failed: ' + detail)
        return result.stdout
    git('config', 'core.autocrlf', 'false')
    git('config', 'core.filemode', 'true')
    git('remote', 'add', 'origin', REMOTE)
    def remote_head():
        lines = git('ls-remote', '--exit-code', '--heads', 'origin', REF, remote=True).decode().splitlines()
        require(len(lines) == 1 and lines[0].split()[1] == REF, 'Unexpected target ref advertisement')
        return lines[0].split()[0]
    require(remote_head() == OLD, 'PR26 has advanced; refusing delivery')
    git('fetch', '--depth=1', '--no-tags', '--no-recurse-submodules', '--no-auto-maintenance',
        'origin', reconstruction.STAGING_COMMIT, reconstruction.BASE_MAIN, OLD,
        *(spec['latest_main'] for spec in stage_specs), remote=True)
    git('checkout', '--detach', reconstruction.STAGING_COMMIT)
    report = reconstruction.safe_file(repo, reconstruction.EVIDENCE + '/reviews/final-artifact-acceptance.md')
    report_raw = reconstruction.pinned(report, reconstruction.REPORT_SHA)
    absolute = reconstruction.ABSOLUTE_REPORT
    if absolute.exists():
        require(not absolute.is_symlink() and absolute.read_bytes() == report_raw, 'Existing logical report differs')
    else:
        require(absolute.parent.is_dir() and not absolute.parent.is_symlink(), 'Workflow must prepare the owned logical report directory')
        with absolute.open('xb') as stream:
            stream.write(report_raw)
    archive = private / 'accepted-original.zip'
    artifact = fetch_artifact(token, archive)
    with patch.dict(os.environ, clean_env, clear=True):
        reconstructed = reconstruction.reconstruct(repo, archive, inputs, private)
    manifest = reconstruction.json_read(reconstruction.pinned(inputs / 'source-manifest.json', reconstruction.SOURCE_MANIFEST_SHA))
    metadata = manifest['commit']
    commit_env = {**clean_env, 'GIT_AUTHOR_NAME': metadata['author'], 'GIT_AUTHOR_EMAIL': metadata['email'],
                  'GIT_AUTHOR_DATE': metadata['date'], 'GIT_COMMITTER_NAME': metadata['author'],
                  'GIT_COMMITTER_EMAIL': metadata['email'], 'GIT_COMMITTER_DATE': metadata['date']}
    commit = git('-c', 'commit.gpgSign=false', 'commit-tree', reconstruction.FINAL_TREE,
                 '-p', OLD, '-p', reconstruction.BASE_MAIN, data=metadata['message'].encode(), env=commit_env).decode().strip()
    require(commit == reconstruction.FINAL_COMMIT, 'Constructed deterministic first-stage commit differs')
    git('reset', '--hard', commit)
    stage_results = []
    for name in STAGE_DESCRIPTORS:
        with patch.dict(os.environ, clean_env, clear=True):
            result = staged.apply_stage(repo, inputs, name)
        stage_results.append(result)
        git('reset', '--hard', result['commit'])
    require(git('rev-parse', 'HEAD').decode().strip() == NEW
            and git('rev-parse', 'HEAD^{tree}').decode().strip() == FINAL_TREE
            and git('status', '--porcelain', '--untracked-files=all') == b'',
            'Final isolated delivery checkout differs')
    git('merge-base', '--is-ancestor', OLD, NEW)
    require(remote_head() == OLD, 'PR26 moved during reconstruction; refusing delivery')
    hooks = private / 'trusted-hooks'
    hooks.mkdir()
    hook = hooks / 'pre-push'
    hook.write_bytes(hook_raw)
    hook.chmod(0o755)
    marker = private / 'advertised-old-guard.json'
    require(not marker.exists(), 'Refuse reused guard marker')
    push_env = {**remote_env, 'JAIN_DELIVERY_PRIVATE_DIR': str(private), 'JAIN_DELIVERY_GUARD_MARKER': str(marker)}
    pushed = git('-c', 'core.hooksPath=' + str(hooks), '-c', 'push.followTags=false',
                 '-c', 'push.recurseSubmodules=no', 'push', '--porcelain', '--no-follow-tags',
                 '--recurse-submodules=no', 'origin', NEW + ':' + REF, env=push_env).decode()
    guard = reconstruction.json_read(marker.read_bytes())
    require(guard == {'remote': REMOTE, 'ref': REF, 'old': OLD, 'new': NEW,
                      'run_id': os.environ['GITHUB_RUN_ID'], 'run_attempt': os.environ['GITHUB_RUN_ATTEMPT']},
            'One-use advertised-old guard record differs')
    require(remote_head() == NEW, 'Post-push target head differs; do not retry automatically')
    result = {'status': 'exact-reviewed-tree-delivered-with-nonforced-advertised-old-CAS',
              'repository': REPO, 'target_ref': REF, 'old': OLD, 'new': NEW,
              'tree': FINAL_TREE, 'parents': FINAL_PARENTS,
              'source_reconstruction': reconstructed, 'integration_stages': stage_results,
              'artifact': artifact, 'guard': guard,
              'delivery_pr': event['number'], 'delivery_helper_head': event['pull_request']['head']['sha'],
              'push_output': pushed, 'merge_performed': False, 'proof_execution': False,
              'scope': 'Only the reviewed PR26 branch was updated; main, other branches and validation refs were not pushed.'}
    output = Path(os.environ['RUNNER_TEMP']) / 'trine-continuity-delivery-receipt.json'
    require(not output.exists(), 'Refuse a prior delivery receipt')
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
