from pathlib import Path
import hashlib
import json
import subprocess
import re
import time
import collections

ROOT = Path('/workspace/library-files/jain-6e96-recovery/repo/.lake/packages/mathlib')
PIN = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
DEST = Path('/tmp/jain-0d075/future60')
raw = (DEST / 'mathlib-targets.json').read_bytes()
if hashlib.sha256(raw).hexdigest() != 'cd7e6efc94ca5216d7becd0724f4ead95cf97ba1d3e28765e2ede3d7f6175755':
    raise ValueError('Bootstrap map bytes differ')
head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True, timeout=10).strip()
if head != PIN:
    raise ValueError('Package checkout differs')
tree = subprocess.check_output(['git', 'ls-tree', '-r', '--full-tree', PIN], cwd=ROOT, text=True, timeout=15)
blobs = {line.split('\t', 1)[1]: line.split()[2] for line in tree.splitlines() if '\t' in line}
targets = json.loads(raw)['cache_frontier']
wanted = {'Mathlib.Analysis.Calculus.FDeriv.Add', 'Mathlib.LinearAlgebra.FiniteDimensional.Defs',
          'Mathlib.Topology.UniformSpace.Separation'}

def header(text):
    pos = 0
    imports = []
    def skip(pos):
        while pos < len(text):
            if text[pos].isspace():
                pos += 1
            elif text.startswith('--', pos):
                end = text.find('\n', pos)
                pos = len(text) if end < 0 else end
            elif text.startswith('/-', pos):
                pos += 2
                depth = 1
                while depth and pos < len(text):
                    if text.startswith('/-', pos):
                        depth += 1
                        pos += 2
                    elif text.startswith('-/', pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                if depth:
                    raise ValueError('Unclosed header comment')
            else:
                break
        return pos
    while True:
        pos = skip(pos)
        keyword = re.match(r'(?:module|prelude)\b', text[pos:])
        if keyword:
            pos += keyword.end()
            continue
        keyword = re.match(r'(?:public\s+)?import\s+(?:all\s+)?', text[pos:])
        if not keyword:
            break
        pos += keyword.end()
        name = re.match(r'[A-Za-z_][A-Za-z0-9_\x27]*(?:\.[A-Za-z_][A-Za-z0-9_\x27]*)*', text[pos:])
        if not name:
            raise ValueError('Unrecognized imported module')
        imports.append(name.group())
        pos += name.end()
    return imports

queue = collections.deque(targets)
parent = {m: None for m in targets}
read = {}
found = {}
start = time.monotonic()
while queue and set(found) != wanted:
    if time.monotonic() - start > 40:
        raise ValueError('Bounded static reachability check timed out')
    module = queue.popleft()
    if not module.startswith('Mathlib.'):
        continue
    path = module.replace('.', '/') + '.lean'
    data = (ROOT / path).read_bytes()
    git = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    if blobs.get(path) != git:
        raise ValueError('Immutable package source mismatch ' + module)
    imports = header(data.decode('utf8'))
    read[module] = {'path': path, 'git_blob': git, 'sha256': hashlib.sha256(data).hexdigest(),
                    'imports': imports}
    if module in wanted:
        chain = []
        current = module
        while current is not None:
            chain.append(current)
            current = parent[current]
        found[module] = list(reversed(chain))
    for dep in imports:
        if dep.startswith('Mathlib.') and dep not in parent:
            parent[dep] = module
            queue.append(dep)
if set(found) != wanted:
    raise ValueError('The frozen frontier does not reach all new Mathlib modules')
witnesses = set(module for path in found.values() for module in path)
report = {
    'schema': 'jain-0d075-frozen-mathlib-bootstrap-static-reachability/v1',
    'status': 'all-three-new-mathlib-boundaries-reached',
    'scope': 'Exact source import witnesses under the pinned package revision; not execution of the cache downloader.',
    'package_revision': PIN,
    'target_map_git_blob': 'b7deb4a275dadfabca1646fa43f346a20aa2f6ed',
    'target_map_sha256': hashlib.sha256(raw).hexdigest(),
    'cache_frontier_count': len(targets),
    'paths_from_frozen_frontier': found,
    'source_witnesses': {module: read[module] for module in sorted(witnesses)},
    'counts': {'scanned_immutable_sources': len(read), 'witness_sources': len(witnesses)},
    'limits': [
        'Every witness source was byte-matched to the package Git tree before parsing its header.',
        'No cache installation or Lean invocation. The later runner still must rehash all actual restored companion files.',
        'The extra TauCeti family is requested automatically by the existing restore_tauceti function because it enumerates the qualified requirements map.',
    ],
}
path = DEST / 'bootstrap-reachability-review.json'
path.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': report['status'], 'counts': report['counts'], 'paths': found,
                  'bytes': path.stat().st_size, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}, indent=2))
