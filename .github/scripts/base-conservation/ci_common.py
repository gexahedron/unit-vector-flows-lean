"""CI-only constants and evidence helpers; importing this file has no side effects."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess

BASE = Path('/workspace/scratch/33b22a72589c')
REPO = BASE / 'unit-vector-flows-lean'
BUILD = BASE / 'build'
TOOLCHAIN = Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
SOURCE_HEAD = '1cabafaff1e8a0c9833e419511dd08a774218a27'
BRANCH = 'refs/heads/codex/base-conservation-verification-20261206-33b22'
BINARY_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
PARTS = ('.olean', '.olean.private', '.olean.server', '.ir', '.ilean', '.ir.sig')
CONFIGS = ('lean-toolchain', 'lake-manifest.json', 'lakefile.toml')
SCRIPTS = Path(__file__).parent


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def guard(prepared=True):
    """Must precede access to our mirrored live-workspace logical paths."""
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('RUNNER_OS') == 'Linux'
            and os.environ.get('GITHUB_REPOSITORY') == 'gexahedron/unit-vector-flows-lean'
            and os.environ.get('GITHUB_REF') == BRANCH,
            'Only the dedicated GitHub-hosted conservation runner may execute this helper')
    if prepared:
        marker = json.loads((BASE / '.conservation-ci-owned.json').read_text())
        require(marker == {'run_id': os.environ['GITHUB_RUN_ID'],
                           'run_attempt': os.environ['GITHUB_RUN_ATTEMPT'],
                           'source_commit': SOURCE_HEAD}, 'Wrong isolated-run ownership marker')


def sha(path):
    path = Path(path)
    before = path.stat()
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    after = path.stat()
    signature = lambda st: (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    require(signature(before) == signature(after), f'File changed while hashing: {path}')
    return h.hexdigest()


def write_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def expected():
    return json.loads((SCRIPTS / 'expected-sources.json').read_text())


def check_sources():
    guard()
    spec = expected()
    actual = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', 'HEAD'], text=True).strip()
    require(actual == SOURCE_HEAD == spec['source_commit'], 'Wrong immutable proof-source commit')
    subprocess.run(['git', '-C', str(REPO), 'diff', '--exit-code', 'HEAD', '--'], check=True)
    require({p: sha(REPO / p) for p in spec['files']} == spec['files'], 'Frozen proof/config hash mismatch')
    digest = hashlib.sha256(''.join(p + '\0' + spec['files'][p] + '\n'
                                   for p in spec['implementation_paths']).encode()).hexdigest()
    require(digest == spec['implementation_digest'], 'Incorrect implementation aggregate')
    require(sha(TOOLCHAIN / 'bin/lean') == BINARY_SHA, 'Wrong compiler binary')
    return spec


def builder():
    guard()
    spec = importlib.util.spec_from_file_location('conservation_ci_builder', BUILD / 'lean_build.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def source_dag(b, nodes):
    """Complete source DAG, including package configs and resolved source paths."""
    packages = {}
    records = {}
    for name, node in sorted(nodes.items()):
        root = node['root']
        if str(root) not in packages:
            packages[str(root)] = b.package_configuration(node)
        records[name] = {'source': str(node['source']),
                         'source_realpath': str(node['source'].resolve()),
                         'source_sha256': sha(node['source']), 'root': str(root),
                         'output': str(node['output']), 'imports': node['imports'],
                         'package_options': b.package_options(name, node)}
    return {'schema': 'gexahedron.base-conservation-ci-source-dag/v1',
            'source_commit': SOURCE_HEAD, 'compiler_sha256': BINARY_SHA,
            'root_configuration': {str(REPO / p): sha(REPO / p) for p in CONFIGS},
            'package_configuration': packages, 'modules': records}


def validate_ready(b, nodes):
    """Dependency-ordered receipt validation; this grants CI evidence only."""
    done, visited = set(), set()
    strict = set(expected()['targets'])
    def visit(name):
        if name not in nodes:
            return True
        if name in visited:
            return name in done
        visited.add(name)
        if all(visit(d) for d in nodes[name]['imports']):
            if b.pinned_external(name, nodes[name]) or b.local_receipt_current(name, nodes[name], name in strict):
                done.add(name)
        return name in done
    for name in nodes:
        visit(name)
    return done
