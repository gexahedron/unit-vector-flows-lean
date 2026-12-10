"""Read-only source inventory and exact product-rule spot check for PR262.

This does not invoke Lean, any author checker, a cache operation or a network API.
It is a referee's small independent check, not compiler or mathematical acceptance.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

CHECKOUT = Path('/private/tmp/jain-pr262-validation-20261210')
OUT = Path('/private/tmp/jain-pr262-reviews/contract')
BASE = 'JainFirst/Unconditional/ContinuationIdentityFace/'
INITIAL_REV = 'fd29d01c2f44941901e83f1fdf1ac4c22f588936'
REV = sys.argv[1] if len(sys.argv) > 1 else INITIAL_REV
SUFFIX = '' if REV == INITIAL_REV else '-' + REV[:12]


def git(*args: str) -> bytes:
    return subprocess.check_output(['git', *args], cwd=CHECKOUT)


def read(path: str, rev: str = REV) -> str:
    return git('show', f'{rev}:{path}').decode()


def lean_without_comments(s: str) -> str:
    # Preserve newlines and code strings; source declaration extraction does not
    # try to infer kernel dependencies from text.
    result, i, depth = [], 0, 0
    while i < len(s):
        if s[i:i+2] == '/-':
            depth += 1
            result += [' ', ' ']
            i += 2
        elif depth and s[i:i+2] == '-/':
            depth -= 1
            result += [' ', ' ']
            i += 2
        elif depth:
            result.append('\n' if s[i] == '\n' else ' ')
            i += 1
        elif s[i:i+2] == '--':
            j = s.find('\n', i)
            if j < 0:
                result.extend(' ' * (len(s) - i))
                break
            result.extend(' ' * (j-i))
            i = j
        else:
            result.append(s[i])
            i += 1
    assert depth == 0
    return ''.join(result)


manifest = json.loads(read('ci/lean/contributions/identity-face-count-20261210-969b.json'))
assert manifest['action'] == 'continuation-homotopies--identity-face-count'
assert len(manifest['roots']) == 12 and len(manifest['audits']) == 1
audit = read(BASE + 'Audit.lean')
required_part = audit.split('let required :', 1)[1].split('unless owners.size', 1)[0]
required = re.findall(r'\(`([^,]+), `([^,]+), "(theorem|definition)"\)', required_part)
assert len(required) == len(set(x[0] for x in required)) == 70
decls, bindings = [], []
for root in manifest['roots']:
    path = root.replace('.', '/') + '.lean'
    text = read(path)
    code = lean_without_comments(text)
    assert not re.search(r'\b(?:sorry|admit|axiom)\b', code), path
    for m in re.finditer(r"(?m)^(?:@\[[^\n]*\]\s+)?(theorem|def)\s+([A-Za-z0-9_']+)", code):
        kind = 'theorem' if m[1] == 'theorem' else 'definition'
        namespace = 'JainFirst.Unconditional.ContinuationIdentityFace'
        if path.endswith('/Selected.lean'):
            namespace += '.Selected'
        decls.append({'name': namespace + '.' + m[2], 'owner': root, 'kind': kind,
                      'line': code[:m.start()].count('\n') + 1})
    bindings.append({'path': path, 'git_blob': git('rev-parse', f'{REV}:{path}').decode().strip(),
                     'sha256': hashlib.sha256(text.encode()).hexdigest(),
                     'lines': text.count('\n')})
assert {(d['name'], d['owner'], d['kind']) for d in decls} == set(required)
assert len(decls) == 70
bindings.append({'path': BASE + 'Audit.lean',
                 'git_blob': git('rev-parse', f'{REV}:{BASE}Audit.lean').decode().strip(),
                 'sha256': hashlib.sha256(audit.encode()).hexdigest(),
                 'lines': audit.count('\n')})

original = json.loads(read('blueprint/milestones.json', 'origin/main'))
node = next(n for n in original['nodes'] if n['id'] == manifest['action'])
upstream = next(n for n in original['nodes'] if n['id'] == 'continuation-analysis--identity-face-regularity')
(OUT / f'original-contract{SUFFIX}.json').write_text(json.dumps({
    'main_revision': git('rev-parse', 'origin/main').decode().strip(),
    'count_node': node, 'identity_regularity_node': upstream,
}, indent=2, ensure_ascii=False) + '\n')


# Independent exact nonconstant-frame check. Physical frame F=I; second frame
# G=[[1,s+2t],[0,1]], A=G^-1. J rotates by 90 degrees. Physical linearized
# residual is D=ds+J dt. In G coordinates D_G(zeta)=A[(G_s zeta+G zeta_s)
# + J(G_t zeta+G zeta_t)]. Verify D_G(jet(A eta))=A D(jet eta).
def madd(a, b): return tuple(tuple(x+y for x, y in zip(ra, rb)) for ra, rb in zip(a, b))
def mneg(a): return tuple(tuple(-x for x in row) for row in a)
def mv(a, v): return tuple(sum(x*y for x, y in zip(row, v)) for row in a)
def vadd(*vs): return tuple(sum(xs) for xs in zip(*vs))

J = ((Q(0), Q(-1)), (Q(1), Q(0)))
Gs = ((Q(0), Q(1)), (Q(0), Q(0)))
Gt = ((Q(0), Q(2)), (Q(0), Q(0)))
As, At = mneg(Gs), mneg(Gt)
cases, derivative_terms_essential = 0, 0
for s in (Q(-2), Q(0), Q(2, 3)):
    for t in (Q(0), Q(1, 4), Q(1)):
        h = s + 2*t
        G = ((Q(1), h), (Q(0), Q(1)))
        A = ((Q(1), -h), (Q(0), Q(1)))
        for eta, es, et in (
            ((Q(1), Q(2)), (Q(3), Q(4)), (Q(5), Q(6))),
            ((Q(-3), Q(2, 7)), (Q(0), Q(-1)), (Q(2, 5), Q(1))),
            ((Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1))),
        ):
            zeta = mv(A, eta)
            zs = vadd(mv(As, eta), mv(A, es))
            zt = vadd(mv(At, eta), mv(A, et))
            physical_s = vadd(mv(Gs, zeta), mv(G, zs))
            physical_t = vadd(mv(Gt, zeta), mv(G, zt))
            left = mv(A, vadd(physical_s, mv(J, physical_t)))
            right = mv(A, vadd(es, mv(J, et)))
            assert left == right
            # A deliberately incorrect value-only transform loses dA terms.
            wrong_s = vadd(mv(Gs, zeta), mv(G, mv(A, es)))
            wrong_t = vadd(mv(Gt, zeta), mv(G, mv(A, et)))
            wrong = mv(A, vadd(wrong_s, mv(J, wrong_t)))
            derivative_terms_essential += wrong != right
            cases += 1
assert cases == 27 and derivative_terms_essential > 0

result = {
    'source_revision': REV,
    'counts': dict(Counter(d['kind'] for d in decls)),
    'source_public_inventory_matches_audit': True,
    'implementation_roots': len(manifest['roots']),
    'public_heads': len(decls),
    'axiom_sorry_admit_source_declarations_found': False,
    'exact_first_jet_spot_check_cases': cases,
    'cases_detecting_omitted_frame_derivative_terms': derivative_terms_essential,
    'compiler_or_runtime_audit_performed': False,
    'bindings': bindings,
    'declarations': decls,
}
(OUT / f'independent-checks{SUFFIX}.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k not in ('bindings', 'declarations')}, indent=2))
