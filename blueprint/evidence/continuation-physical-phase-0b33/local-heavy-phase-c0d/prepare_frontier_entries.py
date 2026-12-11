"""Prepare bounded original-dependency evidence, never proof-action acceptance."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

STATE = Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/validation-expanded')
REPO = Path('/home/agent/jain-0b33')
PREFIX = 'blueprint/evidence/continuation-physical-phase-0b33/local-heavy-phase-c0d'


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def prepare(run, source_commit, batch, modules):
    assert 1 <= len(modules) <= 8
    assert batch.isdecimal()
    directory = STATE / 'diagnostics' / run
    qualification_path = directory / 'qualification.json'
    qualification = json.loads(qualification_path.read_text())
    entries, rows = [], []

    def append(path, content):
        entries.append({'path': PREFIX + '/frontier-' + batch + '/' + path,
                        'mode': '100644', 'type': 'blob', 'content': content})

    for module in modules:
        assert module.startswith('JainFirst.')
        assert not module.startswith('JainFirst.Unconditional.ContinuationPhysicalPhase.')
        receipt = directory / (module + '.json')
        log = receipt.with_suffix('.log')
        record = json.loads(receipt.read_text())
        assert record['exit_code'] == 0 and record['inputs_stable'] is True
        assert len(record['outputs']) == 6
        assert all(sha(Path(path)) == digest for path, digest in record['outputs'].items())
        assert sha(log) == record['log_sha256']
        rel = module.replace('.', '/') + '.lean'
        source = STATE / 'source' / rel
        assert sha(source) == record['source_sha256']
        committed = subprocess.check_output(['git', '-C', str(REPO), 'show',
                                             source_commit + ':' + rel])
        assert committed == source.read_bytes()
        binding = {'schema': 'physical-phase-original-frontier-pass-0b33/v1',
                   'module': module, 'source_commit': source_commit,
                   'source_sha256': record['source_sha256'], 'run': run,
                   'receipt_sha256': sha(receipt), 'log_sha256': sha(log),
                   'exit_code': 0, 'inputs_stable': True, 'output_companions': 6,
                   'acceptance': 'original-dependency-frontier-only-no-full-action-acceptance'}
        rows.append(binding)
        append(module + '/receipt.json', receipt.read_text())
        append(module + '/compiler.log', log.read_text())
        append(module + '/binding.json', json.dumps(binding, indent=2) + '\n')
    index = {'schema': 'physical-phase-bounded-frontier-index-0b33/v1',
             'source_commit': source_commit, 'run': run, 'batch': batch,
             'qualification_sha256': sha(qualification_path),
             'qualification_bytes': qualification_path.stat().st_size,
             'qualified_original_modules': len(qualification['qualified']),
             'exact_original_input_output_files': len(qualification['expected_files_sha256']),
             'ordered_nonoriginal_modules': len(qualification['fresh_order']),
             'roots': qualification['roots'], 'passed_original_modules': rows,
             'acceptance': 'bounded-progress-only-owned-targets-and-full-audit-remain-open'}
    append('index.json', json.dumps(index, indent=2) + '\n')
    return entries


if __name__ == '__main__':
    print(json.dumps(prepare(sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:])))
