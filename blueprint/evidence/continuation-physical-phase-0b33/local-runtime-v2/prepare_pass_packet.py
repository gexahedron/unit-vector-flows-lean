"""Prepare bounded actual source/receipt checkpoints after a diagnostic pass."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

STATE = Path('/home/agent/jain-0b33-validation')
REPO = Path('/home/agent/jain-0b33')


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def main(short):
    module = 'JainFirst.Unconditional.ContinuationPhysicalPhase.' + short
    source = STATE / 'source' / (module.replace('.', '/') + '.lean')
    choices = []
    for path in (STATE / 'diagnostics').glob('*/' + module + '.json'):
        record = json.loads(path.read_text())
        if (record.get('exit_code') == 0 and record.get('inputs_stable') is True
                and record.get('source_sha256') == sha(source)):
            choices.append(path)
    receipt = sorted(choices)[-1]
    record = json.loads(receipt.read_text())
    assert len(record['outputs']) == 6
    assert all(sha(Path(path)) == digest for path, digest in record['outputs'].items())
    log = receipt.with_suffix('.log')
    assert sha(log) == record['log_sha256']
    qualification_path = receipt.parent / 'qualification.json'
    qualification = json.loads(qualification_path.read_text())
    index = {'original_qualification_sha256': sha(qualification_path),
             'original_qualification_bytes': qualification_path.stat().st_size,
             'qualified_original_modules': len(qualification['qualified']),
             'exact_original_input_output_hashes': len(qualification['expected_files_sha256']),
             'fresh_order': qualification['fresh_order'],
             'scope': 'Index only; full qualification and output bodies remain in the task disk cache.'}
    head = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
    committed = subprocess.check_output(['git', '-C', str(REPO), 'show',
                                         head + ':' + module.replace('.', '/') + '.lean'])
    binding = {'schema': 'physical-phase-local-owned-pass-0b33/v1', 'module': module,
               'source_sha256': record['source_sha256'],
               'exact_source_commit': head if committed == source.read_bytes() else None,
               'run': receipt.parent.name, 'compiler_sha256': record['compiler_sha256'],
               'exit_code': 0, 'inputs_stable': True, 'fresh_output_count': 6,
               'receipt_sha256': sha(receipt), 'log_sha256': record['log_sha256'],
               'acceptance': 'local-source-diagnostics-only-full-hosted-and-exhaustive-audit-still-required'}
    destination = STATE / 'pass-packets' / short
    destination.mkdir(parents=True, exist_ok=True)
    for name, path in [('source.lean', source), ('receipt.json', receipt), ('compiler.log', log)]:
        (destination / name).write_bytes(path.read_bytes())
    (destination / 'qualification-index.json').write_text(json.dumps(index, indent=2) + '\n')
    (destination / 'binding.json').write_text(json.dumps(binding, indent=2) + '\n')
    print(json.dumps({'module': module, 'destination': str(destination), 'binding': binding}))


if __name__ == '__main__':
    main(sys.argv[1])
