"""Import one provider-pinned PR31 transport artifact into our disposable job.

This changes transport only. Per-module receipt and changed-source replay guards
remain mandatory in the unchanged closure builder.
"""
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

from ci_common import BASE, BUILD, SPEC, guard, require, sha, write_json


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def main():
    guard()
    require(SPEC['restore_mode'] == 'artifact', 'This transport requires artifact mode')
    expected = SPEC['restore_artifact']
    artifact_id = expected['artifact_id']
    require(type(artifact_id) is int and artifact_id > 0, 'Pin one numeric artifact ID')
    token = os.environ['CHECKPOINT_READ_TOKEN']
    repository = 'gexahedron/unit-vector-flows-lean'
    url = f'https://api.github.com/repos/{repository}/actions/artifacts/{artifact_id}'
    headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
               'X-GitHub-Api-Version': '2022-11-28'}
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=120) as response:
        provider = json.load(response)
    require(provider['id'] == artifact_id and not provider['expired'], 'Artifact is missing or expired')
    require(provider['digest'] == expected['artifact_digest'], 'Provider ZIP digest differs')
    require(provider['size_in_bytes'] == expected['artifact_bytes'], 'Provider ZIP size differs')
    require(str(provider['workflow_run']['id']) == expected['export_run_id'], 'Wrong export workflow run')
    require(provider['workflow_run']['head_sha'] == expected['export_head_sha'], 'Wrong export workflow head')
    require(provider['name'] == expected['artifact_name'], 'Wrong immutable artifact name')
    # The API credential is sent only to api.github.com. The signed storage
    # redirect is fetched separately without an Authorization header.
    opener = urllib.request.build_opener(NoRedirect())
    try:
        opener.open(urllib.request.Request(url + '/zip', headers=headers), timeout=120)
    except urllib.error.HTTPError as error:
        require(error.code == 302, 'Expected one authenticated artifact-storage redirect')
        download_url = error.headers['Location']
    else:
        raise RuntimeError('Expected GitHub artifact storage redirect')
    require(urllib.parse.urlparse(download_url).scheme == 'https', 'Artifact transport must use HTTPS')
    transport = BUILD / 'checkpoint-transport'
    transport.mkdir()
    archive_zip = transport / 'provider.zip'
    with urllib.request.urlopen(download_url, timeout=120) as response, archive_zip.open('wb') as output:
        shutil.copyfileobj(response, output, length=1024 * 1024)
    require(archive_zip.stat().st_size == expected['artifact_bytes'], 'Downloaded provider byte count differs')
    require('sha256:' + sha(archive_zip) == expected['artifact_digest'], 'Downloaded provider digest differs')
    with zipfile.ZipFile(archive_zip) as bundle:
        entries = [item for item in bundle.infolist() if not item.is_dir()]
        require({item.filename for item in entries} == {'export-manifest.json', 'project-checkpoint.tar.zst'}
                and len(entries) == 2, 'Unexpected transport members')
        for item in entries:
            require(item.file_size >= 0, 'Invalid ZIP member length')
            with bundle.open(item) as source, (transport / item.filename).open('wb') as output:
                shutil.copyfileobj(source, output, length=1024 * 1024)
    manifest_path = transport / 'export-manifest.json'
    manifest = json.loads(manifest_path.read_text())
    require(manifest['schema'] == 'coherent-collar-pr31-checkpoint-export/v1', 'Unexpected transport schema')
    require(manifest['repository'] == repository, 'Wrong export repository')
    require(manifest['producer_marker'] == SPEC['restore_marker'], 'Wrong checkpoint source/compiler/run marker')
    require(manifest['restore_cache_key'] == SPEC['producer_cache_key'], 'Wrong exported cache key')
    require(manifest['export_run_id'] == expected['export_run_id'], 'Export manifest run differs')
    require(manifest['export_run_attempt'] == expected['export_run_attempt'], 'Export manifest attempt differs')
    require(manifest['archive_name'] == 'project-checkpoint.tar.zst', 'Unexpected inner archive name')
    archive = transport / manifest['archive_name']
    require(archive.stat().st_size == manifest['archive_bytes'], 'Inner archive length differs')
    require(sha(archive) == manifest['archive_sha256'] == expected['archive_sha256'], 'Inner archive digest differs')
    roots = ('unit-vector-flows-lean/.lake/build/lib/lean', 'build/receipts', 'build/logs')
    marker = 'build/ci-cache-pin.json'
    def allowed(relative):
        return relative == marker or any(relative == root or relative.startswith(root + '/') for root in roots)
    for relative in manifest['files']:
        parts = pathlib.PurePosixPath(relative)
        require(not parts.is_absolute() and '..' not in parts.parts and allowed(relative), 'Manifest path escapes allowed cache roots')
    observed = set()
    decompressor = subprocess.Popen(['zstd', '-d', '--stdout', str(archive)], stdout=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=decompressor.stdout, mode='r|') as bundle:
            for item in bundle:
                relative = item.name.rstrip('/')
                parts = pathlib.PurePosixPath(relative)
                require(not parts.is_absolute() and '..' not in parts.parts and allowed(relative), 'Archive path escapes allowed cache roots')
                destination = BASE / relative
                require(not destination.is_symlink() and all(not p.is_symlink() for p in destination.parents
                            if p.is_relative_to(BASE)), 'Cache extraction would traverse a symlink')
                if item.isdir():
                    destination.mkdir(parents=True, exist_ok=True)
                    continue
                require(item.isreg() and relative in manifest['files'] and relative not in observed,
                        'Unexpected, duplicated or non-regular archive member')
                record = manifest['files'][relative]
                require(item.size == record['bytes'], 'Cached file size differs')
                destination.parent.mkdir(parents=True, exist_ok=True)
                digest = hashlib.sha256()
                with bundle.extractfile(item) as source, destination.open('wb') as output:
                    for chunk in iter(lambda: source.read(1024 * 1024), b''):
                        digest.update(chunk)
                        output.write(chunk)
                require(digest.hexdigest() == record['sha256'], 'Cached file digest differs: ' + relative)
                observed.add(relative)
        require(decompressor.wait() == 0, 'Checkpoint decompression failed')
    finally:
        if decompressor.poll() is None:
            decompressor.kill()
            decompressor.wait()
    require(observed == set(manifest['files']), 'Checkpoint export is incomplete')
    require(json.loads((BASE / marker).read_text()) == SPEC['restore_marker'], 'Extracted checkpoint marker differs')
    write_json(BUILD / 'checkpoint-provider.json', {
        'provider': provider, 'expected': expected, 'export_manifest_sha256': sha(manifest_path),
        'extracted_files': len(observed), 'producer_marker': manifest['producer_marker'],
        'scope': 'Authenticated candidate transport only; exact per-module acceptance remains mandatory.'})
    archive_zip.unlink()
    archive.unlink()
    guard()


if __name__ == '__main__':
    main()
