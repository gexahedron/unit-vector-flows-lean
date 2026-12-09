#!/usr/bin/env python3
"""Bounded, source-pinned transport of one original Lean CI attempt.

This never runs Lean, restores caches, or grants mathematical acceptance. The
GitHub token is used only for api.github.com; signed storage redirects receive
no Authorization header. Only the compact selected packet and raw diagnostics
are uploaded by the adjacent workflow, never the original multi-GiB cache ZIP.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
BRANCH = 'evidence/autonomous-weights-6c82-transport'
PROOF_HEAD = '3f924377866a9811ab9d4de8891e681ade14f1e9'
PROOF_TREE = '28415ab9f9a51f686b663083dd50f5c21f20afc2'
PUBLISHED_TRANSPORT_HEAD = '156535eded6eb50c65e7379688cd0ccb573b4da0'
PUBLISHED_TRANSPORT_TREE = 'd3a9e67792aaf2a72314e18f04a246c22a2508f4'
RUN, JOB, ATTEMPT = 48190535899, 147916863844, 1
WORKFLOW_ID = 444060126
ORIGINAL_WORKFLOW = '.github/workflows/lean-ci.yml'
ARTIFACT_NAME = 'lean-checkpoint-1'
MAX_ZIP_BYTES = 6 * 1024**3
MAX_JOB_LOG_BYTES = 96 * 1024**2
MAX_PACKET_BYTES = 384 * 1024**2
MAX_UPLOAD_BYTES = 512 * 1024**2
MAX_JSON_BYTES = 16 * 1024**2
POLL_SECONDS = 25
MAX_WAIT_SECONDS = 105 * 60
ROOT = Path(__file__).resolve().parents[2]
API_PREFIX = 'https://api.github.com/repos/' + REPOSITORY


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    temporary.replace(path)


def read_json(path):
    return json.loads(Path(path).read_text())


def safe_message(error):
    # Never stringify network exceptions: their URLs can contain signed queries.
    if isinstance(error, urllib.error.HTTPError):
        return 'HTTPError status=' + str(error.code)
    if isinstance(error, urllib.error.URLError):
        return 'URLError (URL and credentials withheld)'
    if isinstance(error, subprocess.CalledProcessError):
        return 'Subprocess returned exit code ' + str(error.returncode)
    return type(error).__name__ + ': ' + str(error)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


def allowed_storage_url(url):
    parsed = urllib.parse.urlsplit(url)
    host = (parsed.hostname or '').lower()
    return (parsed.scheme == 'https' and not parsed.username and not parsed.password
            and parsed.port in (None, 443)
            and (host in {'github.com', 'api.github.com', 'objects.githubusercontent.com'}
                 or host.endswith('.blob.core.windows.net')
                 or host.endswith('.actions.githubusercontent.com')
                 or host.endswith('.githubusercontent.com')))


class SafeStorageRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        require(allowed_storage_url(new_url), 'Unexpected non-GitHub storage redirect')
        # Reconstruct rather than copying request headers: there is no credential.
        return urllib.request.Request(new_url, headers={'User-Agent': 'jain-6c82-evidence-transport'})


class GitHub:
    def __init__(self, token):
        require(bool(token), 'Missing task-scoped GitHub API token')
        self.token = token
        self.api = urllib.request.build_opener(NoRedirect())
        self.storage = urllib.request.build_opener(SafeStorageRedirect())

    def request(self, path):
        require(path.startswith('/') and not path.startswith('//') and '://' not in path,
                'Only repository-relative primary API paths are allowed')
        return urllib.request.Request(API_PREFIX + path, headers={
            'Authorization': 'Bearer ' + self.token,
            'Accept': 'application/vnd.github+json',
            'X-GitHub-Api-Version': '2022-11-28',
            'User-Agent': 'jain-6c82-evidence-transport',
        })

    def json(self, path, save=None):
        with self.api.open(self.request(path), timeout=30) as response:
            require(response.status == 200, 'Unexpected primary API response status')
            raw = response.read(MAX_JSON_BYTES + 1)
        require(len(raw) <= MAX_JSON_BYTES, 'Primary API JSON exceeds bound')
        value = json.loads(raw)
        if save is not None:
            save.parent.mkdir(parents=True, exist_ok=True)
            save.write_bytes(raw)
        return value

    def binary(self, path, destination, maximum, expected_size=None, expected_digest=None):
        require(not destination.exists(), 'Refusing to overwrite a downloaded artifact')
        request = self.request(path)
        redirect_host = None
        try:
            response = self.api.open(request, timeout=30)
        except urllib.error.HTTPError as error:
            require(error.code in {301, 302, 303, 307, 308}, 'Primary download endpoint failed with HTTP status ' + str(error.code))
            target = error.headers.get('Location', '')
            require(allowed_storage_url(target), 'Unexpected primary artifact storage redirect')
            redirect_host = urllib.parse.urlsplit(target).hostname
            # The Authorization header is deliberately absent on this request
            # and every subsequent storage redirect.
            response = self.storage.open(urllib.request.Request(target, headers={
                'User-Agent': 'jain-6c82-evidence-transport'}), timeout=30)
        h, size = hashlib.sha256(), 0
        pending = destination.with_suffix(destination.suffix + '.part')
        require(not pending.exists(), 'Refusing to overwrite a partial download')
        with response, pending.open('xb') as output:
            declared = response.headers.get('Content-Length')
            if declared:
                require(int(declared) <= maximum, 'Download Content-Length exceeds bound')
                if expected_size is not None:
                    require(int(declared) == expected_size, 'Download Content-Length differs from primary artifact size')
            started, last_notice = time.monotonic(), time.monotonic()
            for block in iter(lambda: response.read(1024 * 1024), b''):
                size += len(block)
                require(size <= maximum, 'Download exceeds explicit byte bound')
                if expected_size is not None:
                    require(size <= expected_size, 'Download exceeds primary artifact size')
                h.update(block)
                output.write(block)
                if time.monotonic() - last_notice >= 25:
                    print('Transported', size, 'bytes in', int(time.monotonic() - started), 'seconds', flush=True)
                    last_notice = time.monotonic()
        if expected_size is not None:
            require(size == expected_size, 'Downloaded ZIP size differs from primary artifact size')
        if expected_digest is not None:
            require(h.hexdigest() == expected_digest, 'Downloaded ZIP digest differs from primary provider digest')
        pending.replace(destination)
        return {'bytes': size, 'sha256': h.hexdigest(), 'redirect_host': redirect_host,
                'authorization_forwarded_to_storage': False}


def validate_run(run):
    require(run['id'] == RUN and run['run_attempt'] == ATTEMPT
            and run['workflow_id'] == WORKFLOW_ID and run['path'] == ORIGINAL_WORKFLOW
            and run['event'] == 'pull_request' and run['head_sha'] == PROOF_HEAD
            and run['head_commit']['id'] == PROOF_HEAD and run['head_commit']['tree_id'] == PROOF_TREE
            and run['repository']['id'] == REPOSITORY_ID and run['repository']['full_name'] == REPOSITORY
            and run['head_repository']['id'] == REPOSITORY_ID and run['head_repository']['full_name'] == REPOSITORY,
            'Original run is not the pinned repository/PR head/workflow/attempt')
    prs = [r for r in run['pull_requests'] if r['number'] == 127]
    require(len(prs) == 1 and prs[0]['head']['sha'] == PROOF_HEAD
            and prs[0]['head']['repo']['id'] == REPOSITORY_ID, 'Original run does not bind PR 127')


def validate_jobs(value):
    require(value['total_count'] == len(value['jobs']) <= 100,
            'Original job inventory is incomplete or unexpectedly large')
    matches = [j for j in value['jobs'] if j['id'] == JOB]
    require(len(matches) == 1, 'Exact original job missing or duplicated')
    job = matches[0]
    require(job['run_id'] == RUN and job['run_attempt'] == ATTEMPT
            and job['head_sha'] == PROOF_HEAD and job['name'] == 'lean', 'Original job identity mismatch')
    return job


def verify_sources(manifest_path):
    data = read_json(manifest_path)
    require(data['source_base'] == PROOF_HEAD and data['source_tree'] == PROOF_TREE
            and data['transport_parent'] == PUBLISHED_TRANSPORT_HEAD
            and data['transport_parent_tree'] == PUBLISHED_TRANSPORT_TREE
            and data['transport_ancestry'] == [PUBLISHED_TRANSPORT_HEAD, PROOF_HEAD]
            and data['original_run'] == RUN and data['original_attempt'] == ATTEMPT
            and data['original_job'] == JOB and data['transport_branch'] == BRANCH,
            'Transport source manifest identity mismatch')
    require(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY
            and os.environ.get('GITHUB_REF_NAME') == BRANCH
            and os.environ.get('GITHUB_EVENT_NAME') == 'push', 'Unexpected transport repository/ref/event')
    for name, value in {**data['original_files'], **data['transport_files']}.items():
        path = ROOT / name
        require(path.is_file() and not path.is_symlink() and sha(path) == value,
                'Sparse source or frozen transport bytes differ: ' + name)
    checked_head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    require(checked_head == os.environ.get('GITHUB_SHA'), 'Sparse checkout differs from transport push commit')
    # Only git object/byte inspection. No source is executed or compiled here.
    parent = subprocess.check_output(['git', 'rev-parse', 'HEAD^'], cwd=ROOT, text=True).strip()
    grandparent = subprocess.check_output(['git', 'rev-parse', 'HEAD^^'], cwd=ROOT, text=True).strip()
    parent_tree = subprocess.check_output(['git', 'rev-parse', parent + '^{tree}'], cwd=ROOT, text=True).strip()
    require(parent == PUBLISHED_TRANSPORT_HEAD and grandparent == PROOF_HEAD
            and parent_tree == PUBLISHED_TRANSPORT_TREE,
            'Frozen transport update must have the exact published parent and designated proof grandparent')
    for name, value in data['original_files'].items():
        committed = subprocess.check_output(['git', 'show', PROOF_HEAD + ':' + name], cwd=ROOT)
        require(hashlib.sha256(committed).hexdigest() == value, 'Original source is not pinned to the designated git object: ' + name)
    return data, checked_head


def find_artifact(api, primary):
    matches = []
    for page in range(1, 11):
        value = api.json('/actions/runs/' + str(RUN) + '/artifacts?per_page=100&page=' + str(page),
                         primary / ('artifacts-page-' + str(page) + '.json'))
        matches += [x for x in value['artifacts'] if x['name'] == ARTIFACT_NAME]
        if len(value['artifacts']) < 100:
            break
    else:
        raise ValueError('Artifact inventory exceeds bounded pagination')
    require(len(matches) <= 1, 'Ambiguous original named artifact')
    if not matches:
        return None
    detail = api.json('/actions/artifacts/' + str(matches[0]['id']), primary / 'artifact.json')
    require(detail['id'] == matches[0]['id'] and detail['name'] == ARTIFACT_NAME
            and not detail['expired'] and 0 < detail['size_in_bytes'] <= MAX_ZIP_BYTES
            and re.fullmatch(r'sha256:[0-9a-f]{64}', detail.get('digest', ''))
            and detail['workflow_run']['id'] == RUN
            and detail['workflow_run']['head_sha'] == PROOF_HEAD
            and detail['workflow_run']['repository_id'] == REPOSITORY_ID
            and detail['workflow_run']['head_repository_id'] == REPOSITORY_ID,
            'Original artifact failed exact producer/digest/size authentication')
    return detail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    primary = args.output / 'primary'
    primary.mkdir()
    report = {'schema': 'jain-autonomous-weights-bounded-transport-6c82/v1',
              'original_run_id': RUN, 'original_job_id': JOB, 'original_attempt': ATTEMPT,
              'original_proof_head': PROOF_HEAD, 'acceptance': 'none-transport-only',
              'started_at': datetime.now(timezone.utc).isoformat(), 'status': 'running'}
    code = 1
    try:
        manifest, transport_head = verify_sources(args.manifest)
        report['transport_source_commit'] = transport_head
        report['source_manifest_sha256'] = sha(args.manifest)
        report['frozen_transport_files'] = manifest['transport_files']
        report['original_source_files'] = manifest['original_files']
        report['transport_producer'] = {key: os.environ.get(key) for key in (
            'GITHUB_REPOSITORY', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'GITHUB_WORKFLOW_SHA',
            'GITHUB_EVENT_NAME', 'GITHUB_SHA', 'GITHUB_REF_NAME')}
        api = GitHub(os.environ.get('JAIN_TRANSPORT_TOKEN', ''))
        deadline = time.monotonic() + MAX_WAIT_SECONDS
        while True:
            run = api.json('/actions/runs/' + str(RUN) + '/attempts/' + str(ATTEMPT), primary / 'run.json')
            validate_run(run)
            if not (primary / 'run-initial.json').exists():
                (primary / 'run-initial.json').write_bytes((primary / 'run.json').read_bytes())
            print('Original run', RUN, 'attempt', ATTEMPT, 'status', run['status'], 'conclusion', run['conclusion'], flush=True)
            if run['status'] == 'completed':
                break
            require(time.monotonic() + POLL_SECONDS < deadline, 'Timed out waiting for the designated original attempt; no acceptance')
            time.sleep(POLL_SECONDS)
        jobs = api.json('/actions/runs/' + str(RUN) + '/attempts/' + str(ATTEMPT) + '/jobs?per_page=100', primary / 'jobs.json')
        job = validate_jobs(jobs)
        require(job['status'] == 'completed', 'Designated original job is not complete')
        report['original_conclusion'] = run['conclusion']
        report['original_job_conclusion'] = job['conclusion']
        report['job_log'] = api.binary('/actions/jobs/' + str(JOB) + '/logs', primary / 'job.log', MAX_JOB_LOG_BYTES)
        artifact = None
        for attempt in range(5):
            artifact = find_artifact(api, primary)
            if artifact is not None:
                break
            if attempt < 4:
                time.sleep(15)
        if artifact is None:
            report['status'] = 'original-completed-without-checkpoint-diagnostics-only'
            code = 0
            return code
        # The original checked integration is recorded in the immutable original
        # checkout log. Do not silently substitute a new current merge ref.
        job_text = (primary / 'job.log').read_text(errors='replace')
        checkouts = re.findall(r"git log -1 --format=['\"]?%H['\"]?\s*\n[^\n]*?([0-9a-f]{40})", job_text)
        # Standard actions/checkout emits a timestamped git log command followed
        # by a timestamped exact commit line. Require one unambiguous candidate.
        require(len(set(checkouts)) == 1, 'Could not uniquely read the actual original checkout commit from raw job log')
        checked = checkouts[0]
        integration = api.json('/git/commits/' + checked, primary / 'integration.json')
        require(integration['sha'] == checked and len(integration['parents']) == 2
                and integration['parents'][1]['sha'] == PROOF_HEAD,
                'Actual original checkout is not the pinned proof-head integration')
        report['original_checked_commit'] = checked
        report['original_checked_tree'] = integration['tree']['sha']
        require(shutil.disk_usage(args.output).free >= artifact['size_in_bytes'] + 1024**3,
                'Runner lacks bounded ZIP plus compact-packet storage allowance')
        original_zip = args.output / 'original-checkpoint.zip'
        report['artifact'] = api.binary('/actions/artifacts/' + str(artifact['id']) + '/zip', original_zip,
                                       MAX_ZIP_BYTES, artifact['size_in_bytes'], artifact['digest'][7:])
        report['artifact'].update(id=artifact['id'], name=artifact['name'])
        with zipfile.ZipFile(original_zip) as archive:
            names = archive.namelist()
            require(len(names) == 2 and set(names) == {'checkpoint.tar.gz', 'checkpoint.sha256'},
                    'Original ZIP does not have the exact standard checkpoint layout')
            checksum_info = archive.getinfo('checkpoint.sha256')
            require(checksum_info.file_size <= 1024, 'Oversize checkpoint checksum member')
            checksum = archive.read('checkpoint.sha256').decode()
            require(re.fullmatch(r'[0-9a-f]{64}  checkpoint\.tar\.gz\n?', checksum), 'Malformed checkpoint checksum')
        temporary = args.output / 'stream-temporary'
        temporary.mkdir()
        env = os.environ.copy()
        env.pop('JAIN_TRANSPORT_TOKEN', None)
        env['TMPDIR'] = str(temporary)
        exporter = ROOT / 'tools/lean/autonomous_weights_selective_transport_6c82.py'
        base = ROOT / 'tools/lean/autonomous_weights_evidence_review_6c82.py'
        command = [sys.executable, str(exporter), '--zip', str(original_zip),
                   '--artifact-api', str(primary / 'artifact.json'), '--run-api', str(primary / 'run.json'),
                   '--jobs-api', str(primary / 'jobs.json'), '--integration-api', str(primary / 'integration.json'),
                   '--job-log', str(primary / 'job.log'), '--repo', str(ROOT),
                   '--independent-reviewer', str(base), '--output', str(args.output / 'packet'), '--budget-mib', '320']
        print('Exporting authenticated raw checkpoint evidence; cache payload will be hashed and discarded.', flush=True)
        subprocess.run(command, cwd=ROOT, env=env, check=True, timeout=12 * 60)
        packet = args.output / 'packet'
        raw_size = sum(p.stat().st_size for p in packet.rglob('*') if p.is_file())
        archive = args.output / 'packet.tar.gz'
        receipt = args.output / 'packet.transport-receipt.json'
        require(raw_size <= MAX_PACKET_BYTES and archive.stat().st_size <= MAX_PACKET_BYTES,
                'Completed compact packet exceeds final 384 MiB bound')
        upload_size = archive.stat().st_size + receipt.stat().st_size + sum(p.stat().st_size for p in primary.rglob('*') if p.is_file())
        require(upload_size < MAX_UPLOAD_BYTES - 1024**2, 'Complete diagnostic upload exceeds 512 MiB bound')
        report['packet'] = {'sha256': sha(archive), 'bytes': archive.stat().st_size,
                            'raw_bytes': raw_size, 'receipt_sha256': sha(receipt),
                            'actual_original_zip_sha256': artifact['digest'][7:]}
        original_zip.unlink()
        report['status'] = 'authenticated-compact-evidence-transported'
        report['original_zip_retained'] = False
        report['proof_status_promoted'] = False
        code = 0
    except Exception as error:
        report['status'] = 'transport-failed-or-incomplete'
        report['error'] = safe_message(error)
        # The workflow intentionally uploads diagnostics on failure. Never leave
        # an incomplete or rejected oversized packet matching its upload paths.
        for name in ('packet.tar.gz', 'packet.transport-receipt.json'):
            (args.output / name).unlink(missing_ok=True)
        print(report['error'], flush=True)
    finally:
        report['finished_at'] = datetime.now(timezone.utc).isoformat()
        write(args.output / 'transport-report.json', report)
        print(json.dumps({'status': report['status'], 'acceptance': 'none-transport-only'}), flush=True)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
