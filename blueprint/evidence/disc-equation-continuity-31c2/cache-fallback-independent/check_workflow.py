"""Bounded review of the proposed cache-admission logic; never a Lean proof check."""

import ast
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile
from unittest import mock
import warnings
import zipfile

import yaml


ROOT = Path(__file__).resolve().parents[4]
PROPOSAL = Path('/home/agent/jain-31c-ci/cache-fallback-proposal/disc-equation-continuity-check-31c2.yml')
REPORT = Path(__file__).resolve().parent
EXPECTED_SHA = '316272209d501b129f9340dfea2357032a735438f05b7149708efc10121f125c'
BASE = '0d4a9043bdf9d80f03633203c182c5278475a565'
WORKFLOW = '.github/workflows/disc-equation-continuity-check-31c2.yml'


def sha(b):
    return hashlib.sha256(b).hexdigest()


proposal = PROPOSAL.read_bytes()
assert sha(proposal) == EXPECTED_SHA
old = yaml.safe_load(subprocess.check_output(['git', 'show', BASE + ':' + WORKFLOW], cwd=ROOT))
new = yaml.safe_load(proposal)
steps = new['jobs']['check']['steps']
fallback = next(s for s in steps if s.get('name') == 'Restore pinned full checkpoint after an owned-cache miss')
assert fallback['if'] == "steps.incremental-cache.outputs.cache-matched-key == ''"
assert fallback['env'] == {'GH_TOKEN': '${{ github.token }}'}
assert new['permissions'] == {'contents': 'read', 'actions': 'read'}
assert new['concurrency'] == old['concurrency']
rest = next(s for s in steps if s.get('uses') == 'actions/cache/restore@v4')
save = next(s for s in steps if s.get('uses') == 'actions/cache/save@v4')
assert rest['id'] == 'incremental-cache'
assert rest['with']['path'] == save['with']['path'] == '.lean-ci/cache'
assert set(rest['with']) == {'path', 'key', 'restore-keys'}
assert set(save['with']) == {'path', 'key'} and 'id' not in save
prefix = 'lean-v1-${{ steps.key.outputs.key }}-disc-equation-31c2-full-48183448529-1-'
assert rest['with']['key'] == save['with']['key'] == prefix + '${{ github.sha }}-${{ github.run_attempt }}'
assert rest['with']['restore-keys'] == prefix + '\n'
normalized = copy.deepcopy(new)
normalized['jobs']['check']['steps'].remove(fallback)
for step in normalized['jobs']['check']['steps']:
    if step.get('uses') in {'actions/cache/restore@v4', 'actions/cache/save@v4'}:
        prior = next(s for s in old['jobs']['check']['steps'] if s.get('uses') == step['uses'])
        step.pop('id', None)
        step['with'] = prior['with']
assert normalized == old

shell = fallback['run'].splitlines()
assert shell[0] == "python3 - <<'PY'" and shell[-1] == 'PY'
code = '\n'.join(shell[1:-1])
ast.parse(code)
pins = json.loads((REPORT / 'preflight.json').read_text())
assert pins['zipSha256'] in code and pins['innerSha256'] in code
assert str(pins['artifact']) + '/zip' in code
assert str(pins['zipBytes']) in code and str(pins['innerBytes']) in code

# These tiny fixtures exercise the workflow's admission boundary. Their
# constants replace the large artifact constants only in this test process.
# No network request, cache restore, Lean invocation, or proof acceptance occurs.
payload = b'non-Lean checkpoint fixture'
payload_sha = sha(payload)


def make_zip(kind):
    stream = io.BytesIO()
    body = payload[:-1] if kind == 'wrong_inner_size' else payload
    checksum = ('0' * 64 if kind == 'wrong_checksum' else payload_sha) + '  checkpoint.tar.gz\n'
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', UserWarning)
        with zipfile.ZipFile(stream, 'w', compression=zipfile.ZIP_STORED) as z:
            member = zipfile.ZipInfo('checkpoint.tar.gz')
            member.create_system = 3
            member.external_attr = ((stat.S_IFLNK | 0o777) if kind == 'symlink' else (stat.S_IFREG | 0o600)) << 16
            z.writestr(member, body)
            z.writestr('checkpoint.tar.gz' if kind == 'duplicate' else 'checkpoint.sha256', checksum.encode())
            if kind == 'foreign_member':
                z.writestr('../../JainFirst/Foreign.lean', b'foreign source')
    return stream.getvalue()


cases = ['valid', 'wrong_zip_size', 'wrong_zip_hash', 'foreign_member', 'duplicate',
         'symlink', 'wrong_inner_size', 'wrong_checksum']
outcomes = []
original_cwd = Path.cwd()
for case in cases:
    fixture = make_zip(case)
    fixed_code = code.replace(str(pins['zipBytes']), str(len(fixture) + (case == 'wrong_zip_size')))
    fixed_code = fixed_code.replace(pins['zipSha256'], '0' * 64 if case == 'wrong_zip_hash' else sha(fixture))
    fixed_code = fixed_code.replace(str(pins['innerBytes']), str(len(payload))).replace(pins['innerSha256'], payload_sha)
    restored = []
    with tempfile.TemporaryDirectory(prefix='fallback-review-31c2-') as directory:
        work = Path(directory)
        (work / '.lean-ci').mkdir()
        (work / 'JainFirst').mkdir()
        sentinel = work / 'JainFirst/Sentinel.lean'
        sentinel.write_text('unchanged source\n')

        def fake_run(args, **kw):
            if args[:4] == ['gh', 'api', '--method', 'GET']:
                assert args[-1].endswith('/actions/artifacts/16228592514/zip')
                kw['stdout'].write(fixture)
                return subprocess.CompletedProcess(args, 0)
            assert args[:3] == ['python3', 'tools/lean/ci.py', 'restore']
            checkpoint = Path(args[3])
            assert checkpoint.read_bytes() == payload
            assert not checkpoint.with_name('artifact.zip').exists()
            assert args[4:] == ['--sha256', payload_sha]
            restored.append(args)
            return subprocess.CompletedProcess(args, 0)

        failed = None
        try:
            os.chdir(work)
            with mock.patch('subprocess.run', side_effect=fake_run), contextlib.redirect_stdout(io.StringIO()):
                exec(compile(fixed_code, '<workflow cache-admission fixture>', 'exec'), {})
        except SystemExit as error:
            failed = str(error)
        finally:
            os.chdir(original_cwd)
        assert sentinel.read_text() == 'unchanged source\n'
        assert list((work / 'JainFirst').iterdir()) == [sentinel]
        assert list((work / '.lean-ci').iterdir()) == []
        assert (len(restored) == 1 and failed is None) if case == 'valid' else (not restored and failed is not None)
        outcomes.append({'case': case, 'expectedOutcome': 'admitted to unchanged restorer' if case == 'valid' else 'rejected before restore',
                         'passed': True, 'failure': failed})

result = {'schema': 'disc-equation-cache-fallback-control-tests-31c2/v1',
          'workflowSha256': EXPECTED_SHA, 'base': BASE, 'syntaxPassed': True,
          'existingControlsUnchangedAfterOnlyDeclaredCacheChanges': True,
          'readOnlyTokenPermissions': True, 'fullMissOnlyGuard': True,
          'nativeAbiPartitionPreserved': True, 'cases': outcomes,
          'realCheckpointDownloaded': False, 'realCacheRestored': False,
          'LeanExecuted': False, 'proofAcceptanceClaimed': False}
(REPORT / 'control-tests.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'passed': True, 'cases': len(cases), 'workflowSha256': EXPECTED_SHA,
                  'LeanExecuted': False, 'proofAcceptanceClaimed': False}))
