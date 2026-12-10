"""Capture one real immutable v6 invocation, including resource diagnostics."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

ROOT = Path('/home/agent/jain-ea06/final-acquisition-48474703915/attempt-2')
SOURCE = ROOT / 'verify_hosted_packet_v6.py'
PIN = '4ecd4b4ae669c9070bc3690b25f05e924b2232dd9b066f1451c84bb047505e11'
OUTPUT = ROOT / 'verification-v6-report.json'
INVOCATION = ROOT / 'verification-v6-invocation.json'


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


assert sha(SOURCE) == PIN
assert not OUTPUT.exists() and not INVOCATION.exists()
command = ['python3', str(SOURCE), '--authority-json', str(ROOT / 'acquisition-authority.json'),
           '--outer-zip', str(ROOT / 'artifact.zip'), '--archive', str(ROOT / 'packet/evidence.tar.gz'),
           '--checksum-file', str(ROOT / 'packet/evidence.sha256'),
           '--outside-manifest', str(ROOT / 'packet/manifest.json'),
           '--git-repo', '/home/agent/jain-ea06/source-git', '--output', str(OUTPUT)]
tracked = [SOURCE, ROOT / 'acquisition-authority.json', ROOT / 'packet/evidence.tar.gz']
before = {str(path): sha(path) for path in tracked}
started = time.time()
samples = []
with (ROOT / 'verification-v6.stdout.log').open('xb') as stdout, (ROOT / 'verification-v6.stderr.log').open('xb') as stderr, (ROOT / 'verification-v6-resource-observations.jsonl').open('x') as observations:
    process = subprocess.Popen(command, stdout=stdout, stderr=stderr, cwd='/')
    while process.poll() is None:
        observation = {'elapsed_seconds': time.time() - started, 'pid': process.pid}
        try:
            status = Path('/proc') / str(process.pid) / 'status'
            wanted = ('VmPeak:', 'VmSize:', 'VmHWM:', 'VmRSS:', 'Threads:')
            observation['process_status'] = [line for line in status.read_text().splitlines() if line.startswith(wanted)]
        except (FileNotFoundError, ProcessLookupError):
            pass
        spool = OUTPUT.with_name(OUTPUT.name + '.streamed')
        observation['raw_members_spooled'] = len(list((spool / 'members').glob('*.gz'))) if spool.exists() else 0
        observation['audit_json_rows_spooled'] = len(list((spool / 'audit-records').glob('*.gz'))) if spool.exists() else 0
        observation['decoded_audit_fields_spooled'] = len(list((spool / 'audit-fields').glob('*.gz'))) if (spool / 'audit-fields').exists() else 0
        observations.write(json.dumps(observation, sort_keys=True) + '\n')
        observations.flush()
        samples.append(observation)
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            pass
    code = process.wait()
after = {str(path): sha(path) for path in tracked}
receipt = {'schema': 'jain-ea06-actual-verifier-invocation/v1',
           'command': command, 'exit_code': code, 'elapsed_seconds': time.time() - started,
           'verifier_sha256': PIN, 'verifier_source_stable': before == after,
           'inputs_before': before, 'inputs_after': after,
           'authority_sha256': after[str(ROOT / 'acquisition-authority.json')],
           'archive_sha256': after[str(ROOT / 'packet/evidence.tar.gz')],
           'report_sha256': sha(OUTPUT) if OUTPUT.exists() else None,
           'stdout_sha256': sha(ROOT / 'verification-v6.stdout.log'),
           'stderr_sha256': sha(ROOT / 'verification-v6.stderr.log'),
           'child_peak_resident_kib': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
           'resource_samples': len(samples), 'acceptance': 'none; independent semantic review remains required'}
INVOCATION.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({key: receipt[key] for key in ('exit_code', 'elapsed_seconds', 'verifier_sha256', 'report_sha256', 'child_peak_resident_kib', 'resource_samples')}))
raise SystemExit(code if code >= 0 else 128 - code)
