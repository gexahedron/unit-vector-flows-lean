"""Identity boundary for the isolated, validation-only PR92 readout helper."""
import hashlib
import json
import os
import pathlib
import subprocess

SCRIPTS = pathlib.Path(__file__).resolve().parent
SPEC = json.loads((SCRIPTS / 'expected-sources.json').read_text())
SOURCE_HEAD = '07c2d8a488c250651245b54e13851938d886dcd3'
# Original receipts and recursive certificates bind these literal paths.
# They are used only inside a fresh, disposable GitHub-hosted runner.
BASE = pathlib.Path('/workspace/scratch/33b22a72589c')
REPO = BASE / 'unit-vector-flows-lean'
BUILD = BASE / 'build'
TOOLCHAIN = pathlib.Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
METADATA = BASE / 'checkpoint-metadata'
CHECKPOINT = BASE
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
BASELINE_DAG = 'e9ac5bb44689935cf4003877ed00ab420ff7f910f30d0d664395ba8b71161d9d'
HEAD_BRANCH = 'codex/relative-readout-focused-validation-20261207-002968'
BASE_BRANCH = 'main'
WORKFLOW_PATH = '.github/workflows/relative-readout-focused-validation-002968.yml'
EVIDENCE = BASE / 'relative-readout-focused-evidence-002968'
EXPECTED_TARGETS = [
    'JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout',
    'JainFirst.Pairwise.NativeRelativeContinuationSectionNativeZero',
    'JainFirst.Pairwise.NativeRelativeContinuationSectionCompactAttachment',
    'JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout',
    'JainFirst.Pairwise.NativeRelativeContinuationSectionReadoutAudit',
]
EXPECTED_AUDIT_SHA256 = '4c880440b11a3d15b9c2becf14cb213b064c83194bcb6491def34cdcb993a165'
EXPECTED_PREREQUISITE_SHA256 = '9b4f8b8bea2e4584cd744185fe1ffd6d54afae681101aaa15a3ee44f416ad790'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    result = hashlib.sha256()
    with pathlib.Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            result.update(block)
    return result.hexdigest()


def canonical_sha(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':'),
                                    ensure_ascii=True).encode()).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def guard(prepared=True):
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux',
            'Run only on this owned isolated GitHub-hosted Linux runner')
    require(os.environ.get('GITHUB_REPOSITORY') == 'gexahedron/unit-vector-flows-lean'
            and os.environ.get('GITHUB_EVENT_NAME') == 'pull_request'
            and os.environ.get('GITHUB_HEAD_REF') == HEAD_BRANCH
            and os.environ.get('GITHUB_BASE_REF') == BASE_BRANCH,
            'Unexpected repository or validation-only pull request')
    event = json.loads(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['pull_request']['head']['repo']['full_name'] == 'gexahedron/unit-vector-flows-lean',
            'Only the same-repository owned validation branch is accepted')
    require(subprocess.check_output(['git', '-C', str(SCRIPTS.parents[2]), 'rev-parse', 'HEAD'],
                                    text=True).strip() == event['pull_request']['head']['sha'],
            'Helper checkout is not the event exact head')
    require(os.environ.get('GITHUB_SHA') == os.environ.get('CONSERVATION_CI_WORKFLOW_SHA'),
            'Executed merge/workflow identity differs')
    require(SPEC['source_commit'] == SOURCE_HEAD, 'The immutable PR92 source pin changed')
    require(SPEC['validation_mode'] == 'full-audit'
            and canonical_sha(SPEC['audits']) == EXPECTED_AUDIT_SHA256,
            'The exhaustive origin/public-kind/Std3 audit inventory changed')
    require(SPEC['targets'] == EXPECTED_TARGETS and len(set(EXPECTED_TARGETS)) == 5
            and set(SPEC['files']) == {m.replace('.', '/') + '.lean' for m in EXPECTED_TARGETS},
            'The four implementation roots plus their fresh audit changed')
    require(len(SPEC['audits']) == 1
            and SPEC['audits'][0]['audit_module'] == EXPECTED_TARGETS[-1]
            and set(SPEC['audits'][0]['required_heads']) == set(EXPECTED_TARGETS[:-1])
            and sum(len(v) for v in SPEC['audits'][0]['required_heads'].values()) == 30,
            'The exact four origins and 30 required public heads are mandatory')
    require(SPEC['prerequisite_count'] == 2226
            and SPEC['prerequisite_source_receipt_sha256'] == EXPECTED_PREREQUISITE_SHA256,
            'The exact 2226 authenticated prerequisite source/receipt inventory changed')
    require(SPEC['checkpoint']['artifact_id'] == 16085657920
            and SPEC['checkpoint']['run_id'] == 47873926158
            and SPEC['checkpoint']['head_sha'] == '097a8bb60d9a9bbac5539fe3250fb289a2119e9b'
            and SPEC['original_provider']['workflow_sha'] == 'c4702f7fc1b8ef227bb2c37e351911a81370afbf'
            and SPEC['restore_marker']['source_commit'] == '2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a',
            'The original checkpoint/provider/workflow/proof identities changed')
    require(not (BUILD / 'relative-homotopy-diagnostic-result.json').exists(),
            'A full-audit run must not inherit diagnostic acceptance state')
    if prepared:
        # Retain this marker name because prepare_ci.py is an unchanged control.
        marker = json.loads((BASE / '.relative-homotopy-ci-owned.json').read_text())
        require(marker['run_id'] == os.environ['GITHUB_RUN_ID']
                and marker['run_attempt'] == os.environ['GITHUB_RUN_ATTEMPT']
                and marker['source_commit'] == SOURCE_HEAD,
                'Workspace belongs to another job/source/attempt')
        require(subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'],
                                        text=True).strip() == SOURCE_HEAD,
                'Proof checkout changed')
        subprocess.run(['git', '-C', str(REPO), 'diff', '--exit-code', 'HEAD', '--'], check=True)
        require(sha(TOOLCHAIN / 'bin/lean') == BINARY_SHA, 'Compiler identity changed')
        require({p: sha(REPO / p) for p in SPEC['files']} == SPEC['files'],
                'Exact target sources changed')
        require({p: sha(REPO / p) for p in SPEC['configuration_files']} == SPEC['configuration_files'],
                'Pinned root configuration changed')
        manifest = SPEC['contribution_manifest']
        require(sha(REPO / manifest['path']) == manifest['sha256']
                and json.loads((REPO / manifest['path']).read_text()) == manifest['content']
                and manifest['content']['roots'] + manifest['content']['audits'] == EXPECTED_TARGETS,
                'The proof contribution manifest differs from the exact five owned roots')
