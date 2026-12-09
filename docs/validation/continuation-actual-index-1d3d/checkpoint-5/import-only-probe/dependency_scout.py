#!/usr/bin/env python3
"""Read-only source graph and preserved-receipt cache survey; no acceptance claim."""
import hashlib
import json
import re
from pathlib import Path

REPO = Path('/home/agent/jain-1d3d/main-repo')
BUILD = Path('/home/agent/jain-1d3d/build')
INDEX = Path('/workspace/library-files/jain-d032-local/old-cohort-transfer/cohort-index.json')
ROOTS = [
    'RetainedMovingKOriginalCollaredRelativeIndex',
    'RetainedMovingKOrderedMeasuredRelativeLoop',
    'RetainedMovingKFixedMeasuredRoundIndex',
    'RetainedMovingKPairedRoundEnds',
    'FiniteHNormalizedAnalyticPacket',
    'FiniteHFixedFredholmOperatorInputs',
    'FiniteHFixedCompactPrincipalReadback',
    'FiniteHFixedTraceAndCoefficientRate',
    'FiniteHFixedRawTracePlanesLagrangian',
    'FiniteHFrozenEndCancellation',
    'FiniteHFrozenCompactFace',
    'FiniteHFrozenSignedSpectrum',
]
ROOTS = ['JainFirst.Unconditional.ContinuationActualIndex.' + x for x in ROOTS]

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def imports(path):
    # Imports are in the initial header. Skip nested comments while reading only
    # that header; strings in subsequent declarations cannot create false edges.
    s = path.read_text()
    result, i = [], 0
    while i < len(s):
        while i < len(s) and s[i].isspace():
            i += 1
        if s.startswith('--', i):
            end = s.find('\n', i)
            i = len(s) if end < 0 else end+1
            continue
        if s.startswith('/-', i):
            depth = 1
            i += 2
            while depth:
                opening,closing = s.find('/-',i),s.find('-/',i)
                if closing < 0:
                    raise ValueError(f'Unterminated comment: {path}')
                if 0 <= opening < closing:
                    depth += 1
                    i = opening+2
                else:
                    depth -= 1
                    i = closing+2
            continue
        end = s.find('\n', i)
        if end < 0:
            end = len(s)
        line = s[i:end].split('--',1)[0].strip()
        i = end+1
        if not line or line in {'module', 'prelude'}:
            continue
        m = re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(.+)', line)
        if m:
            for token in m.group(1).split():
                if token == 'all':
                    continue
                if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9'.]*", token):
                    raise ValueError(f'Unrecognized import token {token!r}: {path}')
                if token not in result:
                    result.append(token)
        else:
            # Lean imports form the initial header; later strings may contain
            # text that happens to begin with the word "import".
            break
    return result

def main():
    index = json.loads(INDEX.read_bytes())['modules']
    graph, paths, missing = {}, {}, []
    def visit(m):
        if m in graph or not m.startswith('JainFirst.'):
            return
        p = REPO.joinpath(*m.split('.')).with_suffix('.lean')
        if not p.is_file():
            missing.append(m)
            return
        paths[m] = p
        graph[m] = imports(p)
        for d in graph[m]:
            visit(d)
    for m in ROOTS:
        visit(m)
    source_matches, absent, changed, broken = [], [], [], []
    for m in graph:
        record = index.get(m)
        if not record:
            absent.append(m)
        elif sha(paths[m]) != record['source_sha256']:
            changed.append(m)
        elif not all(Path(v['path']).is_file() for v in record['outputs'].values()):
            broken.append(m)
        else:
            source_matches.append(m)
    summary = {
        'acceptance': 'source-match-survey-only; recursive input and output qualification still required',
        'roots': ROOTS, 'module_count': len(graph), 'missing_source': missing,
        'source_matches': sorted(source_matches), 'absent_from_index': sorted(absent),
        'changed_source': sorted(changed), 'broken_outputs': sorted(broken), 'graph': graph,
        'source_sha256': {m: sha(p) for m,p in paths.items()},
    }
    (BUILD/'dependency-scout.json').write_text(json.dumps(summary, indent=2)+'\n')
    print(json.dumps({k:len(v) if isinstance(v,list) else v for k,v in summary.items() if k != 'graph' and k != 'source_sha256'},indent=2))
    print('First source-changed dependencies:', changed[:15])
    print('First absent dependencies:', absent[:15])

if __name__ == '__main__':
    main()
