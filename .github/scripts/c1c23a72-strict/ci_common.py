"""Identity boundary for the isolated all-neck correction-bound validation job."""
import hashlib
import json
import os
import pathlib
import subprocess

SCRIPTS = pathlib.Path(__file__).resolve().parent
SPEC = json.loads((SCRIPTS / 'expected-sources.json').read_text())
SOURCE_HEAD = SPEC['source_commit']
BASE = pathlib.Path('/workspace/scratch/33b22a72589c')
REPO = BASE / 'unit-vector-flows-lean'
BUILD = BASE / 'build'
TOOLCHAIN = pathlib.Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
METADATA = BASE / 'checkpoint-metadata'
CHECKPOINT = BASE
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE = '1cabafaff1e8a0c9833e419511dd08a774218a27'
BASELINE_DAG = 'e9ac5bb44689935cf4003877ed00ab420ff7f910f30d0d664395ba8b71161d9d'
HEAD_BRANCH = 'refs/heads/codex/c1c23a72-checkpoint-transport-20261207'
EXPECTED_TARGETS = ['JainFirst.Pairwise.NativeRelativeContinuation' + suffix for suffix in (
    'CurvatureTools', 'CompactCurvature', 'CompactCorrectionBound', 'EndIntegralBound',
    'MovingCurvature', 'MovingCorrectionBound', 'CurvatureAudit')]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with pathlib.Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def guard(prepared=True):
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux', 'Only this isolated hosted runner may execute')
    require(os.environ.get('GITHUB_REPOSITORY') == 'gexahedron/unit-vector-flows-lean'
            and os.environ.get('GITHUB_EVENT_NAME') == 'push'
            and os.environ.get('GITHUB_REF') == HEAD_BRANCH, 'Unexpected repository/event/helper branch')
    require(len(SOURCE_HEAD) == 40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),
            'Immutable proof source is required')
    require(subprocess.check_output(['git', '-C', str(SCRIPTS.parents[2]), 'rev-parse', 'HEAD'],
                                    text=True).strip() == os.environ['GITHUB_SHA'],
            'Helper checkout differs from the exact event commit')
    require(SPEC['validation_mode'] == 'full-audit' and SPEC['targets'] == EXPECTED_TARGETS
            and set(SPEC['files']) == {m.replace('.', '/') + '.lean' for m in EXPECTED_TARGETS},
            'Exact implementation and audit target inventory changed')
    require(len(SPEC['audits']) == 1
            and SPEC['audits'][0]['audit_module'] == EXPECTED_TARGETS[-1]
            and set(SPEC['audits'][0]['required_heads']) == set(EXPECTED_TARGETS[:-1])
            and sum(len(v) for v in SPEC['audits'][0]['required_heads'].values()) == 33
            and all(kind == 'theorem' for heads in SPEC['audits'][0]['required_heads'].values()
                    for kind in heads.values()), 'Six origins and exactly 33 public theorems are mandatory')
    audit_json = json.dumps(SPEC['audits'], sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()
    require(hashlib.sha256(audit_json).hexdigest() == SPEC['audit_inventory_sha256'],
            'Exhaustive origin/public-kind/Std3 audit inventory changed')
    require(set(SPEC['strict_dependencies']).isdisjoint(EXPECTED_TARGETS)
            and set(SPEC['strict_dependency_sources']) == {
                m.replace('.', '/') + '.lean' for m in SPEC['strict_dependencies']},
            'Strict dependency source pin differs')
    if prepared:
        marker = json.loads((BASE / '.relative-homotopy-ci-owned.json').read_text())
        require(marker['run_id'] == os.environ['GITHUB_RUN_ID'] and marker['source_commit'] == SOURCE_HEAD,
                'Disposable workspace belongs to another job/source')
        require(subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
                == SOURCE_HEAD, 'Proof checkout changed')
        require(sha(TOOLCHAIN / 'bin/lean') == BINARY_SHA, 'Compiler identity changed')
        for key in ('files', 'strict_dependency_sources', 'configuration_files'):
            require({p: sha(REPO / p) for p in SPEC[key]} == SPEC[key], 'Pinned ' + key + ' changed')
