#!/usr/bin/env python3
"""Export reviewed blueprint bytes as unreferenced Git objects; never update refs."""
import base64
import copy
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.request

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
EXECUTION_REF = 'refs/heads/codex/identity-blueprint-export-20261210-aa86'
ROOT = Path.cwd()
SOURCE = ROOT / 'source'
OUTPUT = ROOT / 'publication-export'
CONFIG_PATH = Path(__file__).resolve().parents[2] / 'ci/publication/identity-blueprint-aa86.json'
MAX_API_BYTES = 64 * 1024 * 1024
MAX_TEXT_BYTES = 12 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def run_git(*args, env=None, input_bytes=None):
    result = subprocess.run(['git', '-C', str(SOURCE), *args], input=input_bytes,
                            capture_output=True, check=True, env=env)
    return result.stdout.decode().strip()


def safe_path(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts, 'Unsafe path')
    return name


def api(method, endpoint, payload=None):
    """The sole network writer permits three Git-object endpoints, never refs."""
    if method == 'POST':
        require(endpoint in {'git/blobs', 'git/trees', 'git/commits'}, 'Forbidden API mutation')
    else:
        require(method == 'GET' and re.fullmatch(r'git/(blobs|trees|commits)/[0-9a-f]{40}(?:\?recursive=1)?', endpoint),
                'Forbidden API read')
    data = None if payload is None else json.dumps(payload).encode()
    token = os.environ.get('GH_TOKEN')
    require(token, 'Job token missing')
    request = urllib.request.Request('https://api.github.com/repos/' + REPOSITORY + '/' + endpoint,
        data=data, method=method, headers={
            'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
            'X-GitHub-Api-Version': '2022-11-28', 'Content-Type': 'application/json',
            'User-Agent': 'identity-blueprint-export-aa86'})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=120) as response:
                body = response.read(MAX_API_BYTES + 1)
            require(len(body) <= MAX_API_BYTES, 'Oversize API response')
            return json.loads(body)
        except urllib.error.HTTPError as error:
            if error.code not in {408, 429, 500, 502, 503, 504} or attempt == 3:
                raise RuntimeError('Git API ' + method + ' ' + endpoint + ' returned ' + str(error.code)) from None
        except urllib.error.URLError:
            if attempt == 3:
                raise RuntimeError('Git API transport failed for ' + endpoint) from None
        time.sleep(2 ** attempt)
    raise RuntimeError('Unreachable API retry state')


def get_blob(sha):
    record = api('GET', 'git/blobs/' + sha)
    require(record.get('sha') == sha and record.get('encoding') == 'base64', 'Unexpected blob response')
    data = base64.b64decode(record['content'])
    require(len(data) <= MAX_TEXT_BYTES and git_blob(data) == sha, 'Blob bytes do not match Git identity')
    return data


def post_blob(path, data):
    require(len(data) <= MAX_TEXT_BYTES, 'Text export exceeds reviewed bound')
    data.decode('utf-8')
    expected = git_blob(data)
    record = api('POST', 'git/blobs', {'encoding': 'utf-8', 'content': data.decode()})
    require(record.get('sha') == expected, 'GitHub returned a different blob')
    require(get_blob(expected) == data, 'Published blob failed exact readback')
    result = {'path': safe_path(path), 'mode': '100644', 'type': 'blob', 'sha': expected,
              'bytes': len(data), 'sha256': digest(data)}
    print(json.dumps({'exported': result}, sort_keys=True), flush=True)
    return result


def file_binding(path, expected):
    data = (SOURCE / safe_path(path)).read_bytes()
    require(digest(data) == expected['sha256'], 'SHA256 mismatch: ' + path)
    require(git_blob(data) == expected['gitBlob'], 'Git blob mismatch: ' + path)
    return data


def changed_paths():
    raw = subprocess.check_output(['git', '-C', str(SOURCE), 'diff', '--name-only', '-z', 'HEAD'])
    return set(raw.decode().split('\0')) - {''}


def review_objects(config):
    """Authenticate existing accepted documents, without modifying the source tree."""
    result = []
    for item in config['reviewTrees']:
        tree = api('GET', 'git/trees/' + item['sha'] + '?recursive=1')
        require(tree.get('sha') == item['sha'] and not tree.get('truncated'), 'Incomplete review tree')
        entries = [entry for entry in tree['tree'] if entry['type'] != 'tree']
        require(len(entries) == item['files'], 'Unexpected review-tree file count')
        for entry in entries:
            require(entry['type'] == 'blob' and entry['mode'] == '100644', 'Unexpected review-tree entry')
            data = get_blob(entry['sha'])
            name = safe_path(item['path'] + '/' + entry['path'])
            result.append({'path': name, 'sha': entry['sha'], 'mode': '100644', 'type': 'blob',
                           'bytes': len(data), 'sha256': digest(data)})
    for item in config['reviewBlobs']:
        data = get_blob(item['sha'])
        require(digest(data) == item['sha256'], 'Accepted review hash mismatch')
        result.append({'path': item['path'], 'sha': item['sha'], 'mode': '100644', 'type': 'blob',
                       'bytes': len(data), 'sha256': digest(data)})
    return result


def apply_delta(config, delta):
    action = config['action']
    require(delta['action'] == action and delta['publicationSourceCommit'] == config['sourceCommit']
            and delta['baselineMain'] == config['baselineMain'], 'Delta source binding mismatch')
    require(delta['compilerAccepted'] and delta['auditAccepted'] and delta['mathematicalActionAccepted']
            and not delta['acceptancePlaceholdersRemain'], 'Delta is not accepted')
    metadata = {}
    for path, expected in delta['baselineBindings'].items():
        metadata[path] = json.loads(file_binding(path, expected))
    require(set(metadata) == set(config['metadata']), 'Unexpected metadata scope')
    before = copy.deepcopy(metadata)
    milestones = metadata['blueprint/milestones.json']
    catalogue = metadata['blueprint/atomic/catalogue.json']
    audit = metadata['blueprint/evidence/complete-source-audit.json']
    for document in (milestones, catalogue):
        targets = [i for i, node in enumerate(document['nodes']) if node['id'] == action]
        require(len(targets) == 1, 'Target is not unique')
        index = targets[0]
        original = document['nodes'][index]
        for key in delta['protectedActionFields']:
            require(original[key] == delta['candidateAction'][key], 'Protected action field changed: ' + key)
        document['nodes'][index] = copy.deepcopy(delta['candidateAction'])
    packet = delta['candidateSourceEvidencePacket']
    section = delta['candidateAuditSection']
    require(packet['key'] not in catalogue['sourceEvidence'] and section['key'] not in audit,
            'Owned evidence key already exists')
    catalogue['sourceEvidence'][packet['key']] = copy.deepcopy(packet['value'])
    audit['activeContracts'][action] = copy.deepcopy(delta['candidateActiveReview'])
    audit[section['key']] = copy.deepcopy(section['value'])
    additions = delta['sourceSha256Additions']
    require(len(additions) == 16 and not set(additions) & set(audit['sourceSha256']), 'Source hash overlap')
    for path, expected in additions.items():
        require(digest((SOURCE / safe_path(path)).read_bytes()) == expected, 'Accepted Lean input changed: ' + path)
    audit['sourceSha256'].update(additions)
    audit['statusCounts'] = copy.deepcopy(delta['statusCounts']['after'])
    # Explicit whole-object inverse confirms peers, catalogue history and review entries are untouched.
    restored = copy.deepcopy(metadata)
    for path in ('blueprint/milestones.json', 'blueprint/atomic/catalogue.json'):
        original_nodes = {node['id']: node for node in before[path]['nodes']}
        restored[path]['nodes'] = [copy.deepcopy(original_nodes[action]) if n['id'] == action else n
                                   for n in restored[path]['nodes']]
    del restored['blueprint/atomic/catalogue.json']['sourceEvidence'][packet['key']]
    restored_audit = restored['blueprint/evidence/complete-source-audit.json']
    restored_audit['activeContracts'][action] = before['blueprint/evidence/complete-source-audit.json']['activeContracts'][action]
    del restored_audit[section['key']]
    for path in additions:
        del restored_audit['sourceSha256'][path]
    restored_audit['statusCounts'] = before['blueprint/evidence/complete-source-audit.json']['statusCounts']
    require(restored == before, 'Unexpected peer or metadata mutation')
    outputs = {}
    for path, value in metadata.items():
        data = json_bytes(value)
        expected = config['metadata'][path]
        require(digest(data) == expected['sha256'] and git_blob(data) == expected['gitBlob'],
                'Exact reviewed metadata serialization mismatch: ' + path)
        (SOURCE / path).write_bytes(data)
        outputs[path] = data
    require(changed_paths() == set(outputs), 'Source worktree changed beyond three metadata paths')
    return outputs


def main():
    config = json.loads(CONFIG_PATH.read_text())
    require(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY, 'Wrong repository')
    require(os.environ.get('GITHUB_REF') == EXECUTION_REF and os.environ.get('GITHUB_EVENT_NAME') == 'push',
            'This exporter only runs on the separately approved execution branch push')
    require(run_git('rev-parse', 'HEAD') == config['sourceCommit'], 'Source checkout commit mismatch')
    require(run_git('rev-parse', 'HEAD^{tree}') == config['sourceTree'], 'Source checkout tree mismatch')
    require(not run_git('status', '--porcelain'), 'Source checkout is not clean')
    OUTPUT.mkdir(exist_ok=False)
    delta_bytes = get_blob(config['delta']['gitBlob'])
    require(digest(delta_bytes) == config['delta']['sha256'], 'Reviewed delta hash mismatch')
    delta = json.loads(delta_bytes)
    require(delta['builder']['command'] == ['python3', 'blueprint/build.py'], 'Unexpected builder command')
    file_binding('blueprint/build.py', config['builder'])
    for path, expected in delta['currentFrozenInputs'].items():
        file_binding(path, expected)
    paper_names = subprocess.check_output(['git', '-C', str(SOURCE), 'ls-files', '-z', '--', 'paper']).decode().split('\0')
    paper_before = {path: digest((SOURCE / path).read_bytes()) for path in paper_names if path}
    accepted_reviews = review_objects(config)
    metadata = apply_delta(config, delta)
    metadata_objects = [post_blob(path, data) for path, data in metadata.items()]
    # The remote tree is exactly the pinned source plus three metadata files, before review/evidence additions.
    tree = api('POST', 'git/trees', {'base_tree': config['sourceTree'],
        'tree': [{key: entry[key] for key in ('path', 'mode', 'type', 'sha')} for entry in metadata_objects]})
    require(tree.get('sha') == config['metadataTree'], 'Metadata input tree differs from reviewed metadata tree')
    commit = api('POST', 'git/commits', {'message': 'Apply accepted identity-face blueprint metadata for ordinary rendering\n',
        'tree': tree['sha'], 'parents': [config['sourceCommit']]})
    require(re.fullmatch('[0-9a-f]{40}', commit.get('sha', '')), 'Missing actual metadata commit')
    confirmed = api('GET', 'git/commits/' + commit['sha'])
    require(confirmed['tree']['sha'] == config['metadataTree']
            and [p['sha'] for p in confirmed['parents']] == [config['sourceCommit']], 'Metadata commit binding mismatch')
    input_receipt = {'metadataCommit': commit['sha'], 'metadataTree': tree['sha'],
                     'sourceCheckoutCommit': config['sourceCommit'], 'metadataObjects': metadata_objects}
    (OUTPUT / 'metadata-input.json').write_bytes(json_bytes(input_receipt))
    print(json.dumps(input_receipt), flush=True)
    # Verify the local worktree's input tree independently with a private index; no refs are moved.
    index = OUTPUT / 'metadata.index'
    git_dir = Path(run_git('rev-parse', '--absolute-git-dir'))
    shutil.copyfile(git_dir / 'index', index)
    index_env = dict(os.environ, GIT_INDEX_FILE=str(index))
    for item in metadata_objects:
        local = run_git('hash-object', '-w', '--stdin', input_bytes=metadata[item['path']])
        require(local == item['sha'], 'Local metadata blob mismatch')
        run_git('update-index', '--add', '--cacheinfo', '100644,' + local + ',' + item['path'], env=index_env)
    require(run_git('write-tree', env=index_env) == config['metadataTree'], 'Local metadata input tree mismatch')
    index.unlink()
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    env.pop('GH_TOKEN', None)
    env.pop('GITHUB_TOKEN', None)
    with (OUTPUT / 'builder.log').open('wb') as log:
        completed = subprocess.run(['python3', 'blueprint/build.py'], cwd=SOURCE, env=env,
                                   stdout=log, stderr=subprocess.STDOUT, timeout=600)
    require(completed.returncode == 0, 'Unchanged ordinary blueprint builder failed')
    for path, expected in delta['currentFrozenInputs'].items():
        file_binding(path, expected)
    require(paper_before == {path: digest((SOURCE / path).read_bytes()) for path in paper_before}, 'Manuscript changed')
    for path, expected in config['metadata'].items():
        file_binding(path, expected)
    file_binding('blueprint/build.py', config['builder'])
    output_paths = config['generatedOutputs']
    require(set(output_paths) == set(delta['generatedOutputPaths']) and len(output_paths) == 4, 'Output scope mismatch')
    require(set(metadata) <= changed_paths() <= set(metadata) | set(output_paths), 'Unexpected builder mutation')
    generated = [post_blob(path, (SOURCE / path).read_bytes()) for path in output_paths]
    log_object = post_blob(config['receiptPrefix'] + '/builder.log', (OUTPUT / 'builder.log').read_bytes())
    receipt = {'schema': 1, 'status': 'ordinary-blueprint-build-passed',
        'repository': REPOSITORY, 'run': os.environ['GITHUB_RUN_ID'],
        'attempt': os.environ['GITHUB_RUN_ATTEMPT'], 'helperCommit': os.environ['GITHUB_SHA'],
        'compilerSourceCommit': config['compilerSourceCommit'], 'publicationBaseCommit': config['sourceCommit'],
        'baselineMain': config['baselineMain'], 'metadataInputCommit': commit['sha'], 'metadataInputTree': tree['sha'],
        'builder': config['builder'], 'builderCommand': ['python3', 'blueprint/build.py'], 'builderExit': 0,
        'delta': config['delta'], 'metadataObjects': metadata_objects, 'generatedObjects': generated,
        'frozenInputs': delta['currentFrozenInputs'], 'paperSha256Unchanged': paper_before,
        'acceptedReviewObjects': accepted_reviews, 'builderLog': log_object,
        'statusCounts': delta['statusCounts']['after'], 'actionDigest': delta['candidateActiveReview']['nodeSha256'],
        'actualChangedPaths': sorted(changed_paths()), 'remoteRefsMoved': False,
        'leanInvoked': False, 'bundleDownloadedOrRequired': False,
        'completedAt': dt.datetime.now(dt.timezone.utc).isoformat()}
    (OUTPUT / 'publication-receipt.json').write_bytes(json_bytes(receipt))
    receipt_object = post_blob(config['receiptPrefix'] + '/publication-receipt.json', json_bytes(receipt))
    manifest = {'schema': 1, 'metadataCommit': commit['sha'], 'metadataTree': tree['sha'],
        'baseCommit': config['sourceCommit'], 'receipt': receipt_object,
        'treeEntries': metadata_objects + generated + [log_object, receipt_object],
        'reviewTrees': config['reviewTrees'], 'reviewBlobs': config['reviewBlobs'],
        'binaryBundleTransport': 'separate authenticated root-owned step; no binary needed for ordinary builder',
        'refsMoved': False}
    (OUTPUT / 'export-manifest.json').write_bytes(json_bytes(manifest))
    manifest_object = post_blob(config['receiptPrefix'] + '/export-manifest.json', json_bytes(manifest))
    (OUTPUT / 'export-manifest-object.json').write_bytes(json_bytes(manifest_object))
    print('PUBLICATION_EXPORT ' + json.dumps({'manifest': manifest_object, 'receipt': receipt_object,
                                            'metadataCommit': commit['sha'], 'metadataTree': tree['sha']}), flush=True)


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        OUTPUT.mkdir(exist_ok=True)
        (OUTPUT / 'failure.json').write_bytes(json_bytes({'status': 'failed', 'errorType': type(error).__name__,
            'message': str(error), 'refsMoved': False}))
        raise
