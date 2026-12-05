"""Independent finite semantics for the transition-domain referee review.

No Lean imports or upstream proof code are used. Each partial bijection stores
total forward/inverse tables together with separate valid source/target sets.
Run with Python 3; the JSON result is written to standard output.
"""

from itertools import combinations, permutations, product
import json


def equivs(a, b):
    out = []
    for k in range(min(a, b) + 1):
        for src in combinations(range(a), k):
            for tgt in permutations(range(b), k):
                for f0, g0 in ((0, 0), (b - 1, a - 1)):
                    f, g = [f0] * a, [g0] * b
                    for x, y in zip(src, tgt):
                        f[x], g[y] = y, x
                    e = (tuple(f), tuple(g), frozenset(src), frozenset(tgt))
                    if e not in out:
                        out.append(e)
    return out


def sym(e):
    f, g, s, t = e
    return g, f, t, s


def trans(e, d):
    f, g, s, t = e
    p, q, u, v = d
    return (tuple(p[f[x]] for x in range(len(f))),
            tuple(g[q[y]] for y in range(len(q))),
            frozenset(x for x in s if f[x] in u),
            frozenset(y for y in v if q[y] in t))


def restr(e, r):
    f, g, s, t = e
    return f, g, s & r, frozenset(y for y in t if g[y] in r)


def eqsrc(e, d):
    return e[2] == d[2] and all(e[0][x] == d[0][x] for x in e[2])


def main():
    counts = []
    for sizes in ((2, 3, 2, 4), (2, 2, 2, 2), (0, 0, 0, 0)):
        a, b, c, d = sizes
        families = [equivs(a, n) for n in (b, c, d)]
        count = empty = 0
        for e1, e2, e3 in product(*families):
            composite = trans(trans(sym(e1), e2), trans(sym(e2), e3))
            direct = trans(sym(e1), e3)
            pre = frozenset(y for y in range(b) if e1[1][y] in e2[2])
            img = frozenset(e1[0][x] for x in e1[2] & e2[2])
            assert composite[2] == direct[2] & pre
            assert restr(direct, img) == restr(direct, pre)
            assert eqsrc(composite, restr(direct, pre))
            assert eqsrc(composite, direct) == (e1[2] & e3[2] <= e2[2])
            count += 1
            empty += not composite[2]
        counts.append({'sizes': sizes, 'chart_counts': list(map(len, families)),
                       'triples': count, 'empty_triple_domains': empty})

    # Source equivalence does not imply equality of total function extensions,
    # even when the overlap inclusion holds.
    e1 = e3 = ((0, 1), (0, 1), frozenset({0}), frozenset({0}))
    e2 = ((0, 0), (0, 0), frozenset({0}), frozenset({0}))
    lhs = trans(trans(sym(e1), e2), trans(sym(e2), e3))
    rhs = trans(sym(e1), e3)
    assert eqsrc(lhs, rhs) and lhs[0][1] == 0 and rhs[0][1] == 1
    result = {'finite_checks': counts,
              'outside_source_witness': {'source': sorted(lhs[2]),
                                         'composite_at_1': lhs[0][1],
                                         'direct_at_1': rhs[0][1]}}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
