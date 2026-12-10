#!/usr/bin/env python3
"""Read-only extraction of an already completed Actions compiler receipt.

This program neither compiles Lean nor changes repository source or build state.
It verifies the original artifact, retains bounded receipt files, and checks their
hashes against the checkpoint's own complete inventory.
"""
import hashlib, json, pathlib, re, subprocess, tarfile, zipfile

REPO = 'gexahedron/unit-vector-flows-lean'
ARTIFACT = 16455585011
RUN = 48640393013
ATTEMPT = 1
JOB = 149488064670
SIZE = 3671805545
ZIP_SHA = 'b7047b363dd3ba9ca273207c33e973f7941700d14203ea67114d0f60a1c63400'
TAR_SHA = '172318588cfc0d05051b74fd2e342721f06070dc769160eaa6028728ab4debc9'
MERGE = 'cbc16c22bf901587c5d80a5a005db05cdb2eaf25'
HEAD = '5ec8e231f83b2a0805b6d8531187bd7ed7b39cff'

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def api(path):
    return json.loads(subprocess.check_output(['gh', 'api', f'repos/{REPO}/{path}']))

class HashReader:
    def __init__(self, source):
        self.source = source
        self.sha = hashlib.sha256()
        self.size = 0
    def read(self, n=-1):
        need(n >= 0, 'Unbounded archive read')
        data = self.source.read(n)
        self.sha.update(data)
        self.size += len(data)
        return data

def main():
    output = pathlib.Path('receipt')
    output.mkdir()
    meta = api(f'actions/artifacts/{ARTIFACT}')
    run = api(f'actions/runs/{RUN}')
    job = api(f'actions/jobs/{JOB}')
    need(meta['id'] == ARTIFACT and not meta['expired'], 'Wrong or expired original artifact')
    need(meta['size_in_bytes'] == SIZE and meta['digest'] == 'sha256:' + ZIP_SHA,
         'Original artifact metadata differs')
    need(meta['workflow_run']['id'] == RUN, 'Original artifact belongs to another run')
    need(run['run_attempt'] == ATTEMPT and run['head_sha'] == HEAD,
         'Original source run/attempt differs')
    need(run['status'] == 'completed' and run['conclusion'] == 'success',
         'Original compiler run did not succeed')
    need(job['id'] == JOB and job['run_id'] == RUN and job['run_attempt'] == ATTEMPT,
         'Original compiler job differs')
    need(job['status'] == 'completed' and job['conclusion'] == 'success',
         'Original compiler job did not succeed')
    for name, value in [('original-artifact.json', meta), ('original-run.json', run),
                        ('original-job.json', job)]:
        (output / name).write_text(json.dumps(value, indent=2) + '\n')
    archive_path = pathlib.Path('/tmp/original-checkpoint.zip')
    with archive_path.open('wb') as target:
        subprocess.run(['gh', 'api', f'repos/{REPO}/actions/artifacts/{ARTIFACT}/zip'],
                       stdout=target, check=True)
    need(archive_path.stat().st_size == SIZE, 'Original ZIP size differs')
    with archive_path.open('rb') as source:
        need(hashlib.file_digest(source, 'sha256').hexdigest() == ZIP_SHA,
             'Original ZIP SHA256 differs')
    selected = {}
    seen = set()
    checkpoint = None
    with zipfile.ZipFile(archive_path) as archive:
        members = archive.infolist()
        need(len(members) == 2 and {m.filename for m in members} ==
             {'checkpoint.tar.gz', 'checkpoint.sha256'}, 'Unexpected ZIP inventory')
        need(not any(m.flag_bits & 1 for m in members), 'Encrypted ZIP member')
        checksum = archive.read('checkpoint.sha256').decode('ascii').split()
        need(checksum == [TAR_SHA, 'checkpoint.tar.gz'], 'Original tar checksum differs')
        with archive.open('checkpoint.tar.gz') as stream:
            hashed = HashReader(stream)
            with tarfile.open(fileobj=hashed, mode='r|gz', bufsize=1024 * 1024) as tar:
                for member in tar:
                    need(member.name not in seen and member.isfile(),
                         'Duplicate or nonregular tar member')
                    seen.add(member.name)
                    path = pathlib.PurePosixPath(member.name)
                    need(not path.is_absolute() and '..' not in path.parts,
                         'Unsafe tar member')
                    wanted = member.name == 'checkpoint.json' or (
                        path.parts[0] == 'runs' and
                        (member.name.endswith('.json') or member.name.endswith('.log')))
                    if not wanted:
                        continue
                    need(member.size <= 64 * 1024 * 1024, 'Oversized receipt member')
                    data = tar.extractfile(member).read()
                    need(len(data) == member.size, 'Truncated receipt member')
                    target = output / 'raw' / member.name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(data)
                    selected[member.name] = {
                        'sha256': hashlib.sha256(data).hexdigest(), 'bytes': len(data)}
                    if member.name == 'checkpoint.json':
                        checkpoint = json.loads(data)
            while hashed.read(1024 * 1024):
                pass
            need(hashed.sha.hexdigest() == TAR_SHA, 'Original tar SHA256 differs')
            tar_size = hashed.size
    need(checkpoint is not None, 'Missing checkpoint manifest')
    need(set(checkpoint['files_sha256']) | {'checkpoint.json'} == seen,
         'Original complete tar inventory differs from manifest')
    for name, record in selected.items():
        if name != 'checkpoint.json':
            need(record['sha256'] == checkpoint['files_sha256'][name],
                 'Original receipt hash differs from manifest')
    need(checkpoint['source_commit'] == MERGE, 'Original compiled merge differs')
    extraction = {
        'artifactId': ARTIFACT, 'runId': RUN, 'runAttempt': ATTEMPT,
        'jobId': JOB, 'zipSha256': ZIP_SHA, 'zipBytes': SIZE,
        'checkpointSha256': TAR_SHA, 'checkpointBytes': tar_size,
        'originalZipDigestVerified': True, 'checkpointDigestVerified': True,
        'inventoryVerified': True, 'selectedMemberHashesVerified': True,
        'tarMembers': len(seen), 'selected': selected,
        'sourceCommit': checkpoint['source_commit'], 'producer': checkpoint.get('producer'),
        'scope': 'Read-only extraction of original artifact; no compiler was run here.'}
    (output / 'extraction-receipt.json').write_text(json.dumps(extraction, indent=2) + '\n')
    print('RECEIPT_EXTRACT_SUCCESS ' + json.dumps({
        'artifact': ARTIFACT, 'zip_sha256': ZIP_SHA, 'tar_sha256': TAR_SHA,
        'members': len(seen), 'selected': len(selected), 'source_commit': MERGE,
        'receipt_bytes': sum(r['bytes'] for r in selected.values())}))

if __name__ == '__main__':
    main()
