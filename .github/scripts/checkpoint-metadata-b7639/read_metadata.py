#!/usr/bin/env python3
"""Read provider-authenticated metadata without compiling or accepting proofs."""
import hashlib
import json
import os
from pathlib import Path
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = 'gexahedron/unit-vector-flows-lean'
REPOSITORY_ID = 1477884363
ARTIFACT_ID = 16004287221
ARTIFACT_NAME = 'jain-project-checkpoint-pr25-b7639-47688655770-1'
ZIP_BYTES = 639809021
ZIP_SHA256 = '65448bf2725a02c478b371bcbd4f004df10100db7d7635c6eed44b56ca7a49d4'
EXPORT_RUN = 47688655770
EXPORT_HEAD = '272f402ef160903fffc0ab7daec8eab186d208f1'
EXPORT_MERGE = '1289fbab8e4d86ceba1657b0a7dde01c4f4f62bc'
EXPORT_PR_SNAPSHOT_BASE = '5319684cbfc11e3a63c612e1a8a5dd19be8e2807'
EXPORT_MERGE_BASE = 'e18f88e6150a6571de970f157c3f5c55c36e404b'
EXPORTER_SHA256 = '918e32adebee3a2365cb147ecd7bc7a8a8297f12b31c30d9473acc8abca9a001'
CACHE_KEY = 'trine-native-continuity-v5-linux-x64-ecb52-run-47680314318-attempt-1'
MARKER = {
    'schema': 'trine-native-continuity-exact-source-cache/v5',
    'source_commit': 'd010a74756087defeed24f3642741535cae8a0d6',
    'original_baseline_source': '1cabafaff1e8a0c9833e419511dd08a774218a27',
    'compiler_sha256': 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00',
    'run_id': '47680314318', 'run_attempt': '1',
    'scope': 'Per-module receipt and full changed-source replay guards remain mandatory on restoration.',
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


def api(relative, redirect=False):
    token = os.environ.get('JAIN_READ_TOKEN')
    require(bool(token), 'Read-only Actions token required')
    request = urllib.request.Request(
        'https://api.github.com/repos/' + REPOSITORY + '/' + relative,
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(request, timeout=60) as response:
            require(not redirect, 'Artifact endpoint did not return its documented redirect')
            data = response.read(2_000_001)
            require(len(data) <= 2_000_000, 'Unexpectedly large provider response')
            return json.loads(data)
    except urllib.error.HTTPError as error:
        if not (redirect and error.code == 302):
            raise
        location = error.headers.get('Location', '')
        url = urllib.parse.urlparse(location)
        require(url.scheme == 'https' and url.hostname is not None
                and url.hostname.endswith('.blob.core.windows.net')
                and url.port in (None, 443) and not url.username and not url.password,
                'Unexpected artifact storage redirect')
        return location


def main():
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux'
            and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY
            and os.environ.get('GITHUB_EVENT_NAME') == 'pull_request'
            and os.environ.get('GITHUB_HEAD_REF') == 'codex/trine-coherent-invariants-verification-20261206-b7639'
            and os.environ.get('GITHUB_BASE_REF') == 'codex/base-conservation-verification-20261206-33b22',
            'Only the dedicated isolated metadata job may run this reader')
    event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['action'] == 'opened'
            and event['pull_request']['head']['repo']['full_name'] == REPOSITORY,
            'Requires this same-repository validation PR opening')
    provider = api('actions/artifacts/' + str(ARTIFACT_ID))
    require(provider['id'] == ARTIFACT_ID and provider['name'] == ARTIFACT_NAME
            and provider['size_in_bytes'] == ZIP_BYTES
            and provider['digest'] == 'sha256:' + ZIP_SHA256 and not provider['expired']
            and provider['workflow_run']['id'] == EXPORT_RUN
            and provider['workflow_run']['repository_id'] == REPOSITORY_ID
            and provider['workflow_run']['head_repository_id'] == REPOSITORY_ID
            and provider['workflow_run']['head_sha'] == EXPORT_HEAD,
            'Original artifact provider identity differs')
    run = api('actions/runs/' + str(EXPORT_RUN))
    require(run['status'] == 'completed' and run['conclusion'] == 'success'
            and run['run_attempt'] == 1 and run['event'] == 'pull_request'
            and run['path'] == '.github/workflows/jain-checkpoint-export-b7639.yml'
            and run['head_sha'] == EXPORT_HEAD
            and run['head_branch'] == 'codex/trine-compact-escape-verification-20261206-ecb52'
            and len(run['pull_requests']) == 1,
            'Original exporter run binding differs')
    pull = run['pull_requests'][0]
    require(pull['number'] == 25 and pull['head']['sha'] == EXPORT_HEAD
            and pull['head']['ref'] == 'codex/trine-compact-escape-verification-20261206-ecb52'
            and pull['base']['sha'] == EXPORT_PR_SNAPSHOT_BASE
            and pull['base']['ref'] == 'codex/base-conservation-verification-20261206-33b22'
            and all(pull[side]['repo']['id'] == REPOSITORY_ID
                    and pull[side]['repo']['url'] == 'https://api.github.com/repos/' + REPOSITORY
                    and pull[side]['repo']['name'] == 'unit-vector-flows-lean'
                    for side in ('head', 'base')), 'Exporter PR association differs')
    work = Path(os.environ['RUNNER_TEMP']) / 'jain-checkpoint-metadata-b7639'
    require(not work.exists(), 'Refusing to overwrite an earlier metadata inspection')
    work.mkdir()
    output = work / 'output'
    output.mkdir()
    archive_path = work / 'original-artifact.zip'
    location = api('actions/artifacts/' + str(ARTIFACT_ID) + '/zip', redirect=True)
    digest = hashlib.sha256()
    total = 0
    # This request deliberately carries no GitHub Authorization header.
    try:
        opener = urllib.request.build_opener(NoRedirect())
        with opener.open(location, timeout=60) as response, archive_path.open('xb') as destination:
            for data in iter(lambda: response.read(8 * 1024 * 1024), b''):
                total += len(data)
                require(total <= ZIP_BYTES, 'Artifact exceeds its provider-bound byte budget')
                destination.write(data)
                digest.update(data)
    except Exception:
        raise RuntimeError('Provider storage download failed; signed URL omitted') from None
    require(total == ZIP_BYTES and digest.hexdigest() == ZIP_SHA256,
            'Downloaded original ZIP differs from its pinned provider digest')
    with zipfile.ZipFile(archive_path) as archive:
        members = archive.infolist()
        require(len(members) == 3 and {m.filename for m in members} ==
                {'archive.json', 'inventory.json', 'project-checkpoint.tar.gz'}
                and all(not m.is_dir() and not (m.flag_bits & 1)
                        and ((m.external_attr >> 16) & 0o170000) in (0, 0o100000)
                        for m in members), 'Unexpected original ZIP members')
        require(archive.getinfo('archive.json').file_size < 1_000_000
                and archive.getinfo('inventory.json').file_size < 50_000_000,
                'Unexpected metadata size')
        archive_raw = archive.read('archive.json')
        inventory_raw = archive.read('inventory.json')
        record = json.loads(archive_raw)
        inventory = json.loads(inventory_raw)
        require(record['schema'] == 'jain-project-checkpoint-archive/v1'
                and record['inventory_sha256'] == digest_bytes(inventory_raw)
                and record['archive_bytes'] == 618101202
                and record['uncompressed_bytes'] == 1910276378
                and record['modules'] == 2308
                and record['restored_cache_key'] == CACHE_KEY
                and record['producer_marker'] == MARKER
                and record['export_run_id'] == str(EXPORT_RUN), 'Archive metadata differs')
        tar_info = archive.getinfo('project-checkpoint.tar.gz')
        require(tar_info.file_size == record['archive_bytes'], 'Inner archive size differs')
        tar_digest = hashlib.sha256()
        with archive.open(tar_info) as source:
            for data in iter(lambda: source.read(8 * 1024 * 1024), b''):
                tar_digest.update(data)
        require(tar_digest.hexdigest() == record['archive_sha256'], 'Inner archive digest differs')
        identity = inventory['export']
        require(inventory['schema'] == 'jain-transferable-project-checkpoint/v1'
                and inventory['repository'] == REPOSITORY
                and inventory['logical_base'] == '/workspace/scratch/33b22a72589c'
                and inventory['restored_cache_key'] == CACHE_KEY
                and inventory['producer_marker'] == MARKER
                and inventory['uncompressed_bytes'] == record['uncompressed_bytes']
                and len(inventory['accepted_modules']) == record['modules']
                and len(inventory['files']) == record['files']
                and identity['run_id'] == str(EXPORT_RUN) and identity['run_attempt'] == '1'
                and identity['workflow_commit'] == EXPORT_MERGE
                and identity['workflow_sha'] == EXPORT_MERGE
                and identity['ref'] == 'refs/pull/25/merge'
                and identity['head_sha'] == EXPORT_HEAD
                # The provider PR association records the earlier base snapshot;
                # the authenticated merge object has the later base parent.
                # Report the actual event value. Final proof consumer pins ONE.
                and identity['base_sha'] in {EXPORT_PR_SNAPSHOT_BASE, EXPORT_MERGE_BASE}
                and identity['exporter_sha256'] == EXPORTER_SHA256,
                'Inventory producer/export identity differs')
    (output / 'archive.json').write_bytes(archive_raw)
    (output / 'inventory.json').write_bytes(inventory_raw)
    binding = {
        'schema': 'jain-checkpoint-metadata-inspection/v1',
        'source_artifact': provider, 'source_export_run': run,
        'original_zip_sha256': digest.hexdigest(), 'original_zip_bytes': total,
        'archive_record_sha256': digest_bytes(archive_raw),
        'inventory_sha256': digest_bytes(inventory_raw),
        'reader_run_id': os.environ['GITHUB_RUN_ID'],
        'reader_run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
        'reader_workflow_commit': os.environ['GITHUB_SHA'],
        'reader_head_sha': event['pull_request']['head']['sha'],
        'reader_sha256': digest_bytes(Path(__file__).read_bytes()),
        'scope': 'Authenticated metadata transport only. No project outputs extracted, cache changed, Lean invoked, or proof status granted.',
    }
    (output / 'provider-binding.json').write_text(json.dumps(binding, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'archive': record, 'export': identity, 'original_zip_sha256': digest.hexdigest()}, sort_keys=True))


if __name__ == '__main__':
    main()
