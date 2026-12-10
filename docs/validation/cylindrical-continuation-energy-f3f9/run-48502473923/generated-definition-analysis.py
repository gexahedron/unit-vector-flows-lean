#!/usr/bin/env python3
"""Bounded independent inspection of this actual audit's generated definitions.

This reads existing authenticated outputs. It neither elaborates Lean nor changes
the original evidence, and it does not supply the separate public-math review.
"""
from pathlib import Path
from functools import lru_cache
from collections import Counter, defaultdict
import hashlib, json, re

ROOT = Path('/workspace/scratch/f3f967baf236/repo')
PACKET = Path('/tmp/cylindrical-energy-f3f9-48502473923-1-lr7lu5_7/original')
REPLAY = PACKET.parent / 'mechanical-review'
OUT = ROOT / 'docs/validation/cylindrical-continuation-energy-f3f9/run-48502473923/generated-definition-review.json'
PREFIX = b'CYLINDRICAL_CONTINUATION_ENERGY_'

def sha(b): return hashlib.sha256(b).hexdigest()
def descriptor(p):
    b = p.read_bytes()
    return {'bytes': len(b), 'sha256': sha(b)}

audit = (REPLAY/'decoded/audit.log').read_bytes()
index = json.loads((REPLAY/'audit-review/audit-review-index.json').read_bytes())
nodes = {}
for line in audit.splitlines():
    if line.startswith(PREFIX+b'EXPR_NODE '):
        node = json.loads(line.split(b' ', 1)[1])
        assert node['id'] not in nodes
        nodes[node['id']] = node
assert len(nodes) == 45842

def rawname(n):
    if n[0] == 'anonymous':
        assert len(n) == 1
        return ''
    assert n[0] in ('str', 'num') and len(n) == 3
    return '.'.join(x for x in (rawname(n[1]), str(n[2])) if x)

@lru_cache(None)
def app(k):
    args = []
    while nodes[k]['ctor'] == 'app':
        args.append(nodes[k]['arg'])
        k = nodes[k]['fn']
    args.reverse()
    n = nodes[k]
    return rawname(n['name']) if n['ctor'] == 'const' else '@'+n['ctor'], tuple(args)

def literal(k, kind):
    n = nodes[k]
    assert n['ctor'] == 'lit' and n['literal'][0] == kind, (k, n)
    return n['literal'][1]

def numeral(k):
    if nodes[k]['ctor'] == 'lit': return int(literal(k, 'natVal'))
    h, a = app(k)
    assert h == 'OfNat.ofNat' and len(a) == 3
    assert app(a[0]) == ('Nat', ())
    n = int(literal(a[1], 'natVal'))
    assert app(a[2]) == ('instOfNatNat', (a[1],))
    return n

@lru_cache(None)
def name(k):
    h, a = app(k)
    if h == 'Lean.Name.anonymous':
        assert not a
        return ''
    if h in ('Lean.Name.mkStr', 'Lean.Name.mkNum'):
        assert len(a) == 2
        part = literal(a[1], 'strVal') if h.endswith('mkStr') else str(numeral(a[1]))
        return '.'.join(x for x in (name(a[0]), part) if x)
    if h.startswith('Lean.Name.mkStr'):
        count = int(h.removeprefix('Lean.Name.mkStr'))
        assert count == len(a)
        return '.'.join(literal(x, 'strVal') for x in a)
    raise AssertionError(('name', k, h, a))

def list_items(k):
    out = []
    while True:
        h, a = app(k)
        if h == 'List.nil':
            assert len(a) == 1
            return out
        assert h == 'List.cons' and len(a) == 3, (h, a)
        out.append(a[1]); k = a[2]

def preresolved(k):
    out = []
    for x in list_items(k):
        h, a = app(x)
        if h == 'Lean.Syntax.Preresolved.decl':
            assert len(a) == 2 and list_items(a[1]) == []
            out.append({'kind': 'decl', 'name': name(a[0])})
        else:
            assert h == 'Lean.Syntax.Preresolved.namespace' and len(a) == 1
            out.append({'kind': 'namespace', 'name': name(a[0])})
    return out

def syntax_arity(k):
    h, a = app(k)
    if h in ('Lean.Syntax.ident', 'Lean.Syntax.atom', 'Lean.Syntax.node'):
        return len(a) == {'Lean.Syntax.ident': 4, 'Lean.Syntax.atom': 2, 'Lean.Syntax.node': 3}[h]
    m = re.fullmatch(r'Lean.Syntax.node(\d+)', h)
    return bool(m and len(a) == int(m[1])+2)

@lru_cache(None)
def syntax(k):
    assert syntax_arity(k), (k, app(k))
    h, a = app(k)
    if h == 'Lean.Syntax.atom':
        return {'kind': 'atom', 'text': literal(a[1], 'strVal')}
    if h == 'Lean.Syntax.ident':
        sh, sa = app(a[1])
        assert sh == "String.toRawSubstring'" and len(sa) == 1
        nh, na = app(a[2])
        assert nh == 'Lean.addMacroScope' and len(na) == 3
        return {'kind': 'ident', 'text': literal(sa[0], 'strVal'),
                'quoted_name': name(na[1]), 'preresolved': preresolved(a[3])}
    if h == 'Lean.Syntax.node':
        ah, aa = app(a[2])
        assert ah == 'List.toArray' and len(aa) == 2
        child_ids = list_items(aa[1])
    else:
        child_ids = a[2:]
    return {'kind': 'node', 'syntax_kind': name(a[1]), 'children': [syntax(x) for x in child_ids]}

CHILDREN = {'app': ('fn', 'arg'), 'lam': ('type', 'body'),
            'forallE': ('type', 'body'), 'letE': ('type', 'value', 'body'),
            'mdata': ('body',), 'proj': ('struct',)}
def reachable(k):
    seen, todo = set(), [k]
    while todo:
        k = todo.pop()
        if k in seen: continue
        seen.add(k)
        n = nodes[k]
        assert n['ctor'] not in ('fvar', 'mvar')
        todo.extend(n[c] for c in CHILDREN.get(n['ctor'], ()))
    return seen

def syntax_roots(seen):
    candidates = {k for k in seen if syntax_arity(k)}
    children = set()
    for k in candidates:
        h, a = app(k)
        if h == 'Lean.Syntax.node':
            _, aa = app(a[2]); children.update(list_items(aa[1]))
        elif re.fullmatch(r'Lean.Syntax.node\d+', h): children.update(a[2:])
    return sorted(candidates-children)

def leaves(s):
    if s['kind'] in ('ident', 'atom'): return s['text']
    if s['syntax_kind'] == 'hygieneInfo': return ''
    return ''.join(leaves(c) for c in s['children'])

def identifiers(s):
    if s['kind'] == 'ident': return [s]
    if s['kind'] == 'atom' or s['syntax_kind'] == 'hygieneInfo': return []
    return sum((identifiers(c) for c in s['children']), [])

def stripspace(x): return re.sub(r'\s+', '', x)

def record_table(filename, kind, field):
    table = {}
    for row in (REPLAY/'decoded'/filename).read_bytes().splitlines(keepends=True):
        x = json.loads(row); n = x['name']; assert n not in table
        r = index['records'][kind][n]
        assert sha(row) == r['json_payload_sha256']
        original = r['original_stdout']
        b = audit[original['byte_offset']: original['byte_offset']+original['bytes']]
        assert sha(b) == original['sha256']
        assert b == PREFIX+r['marker'].encode()+b' '+row
        field_bytes = x[field].encode('utf-8')
        assert len(field_bytes) == r['metadata'][field+'_bytes']
        assert sha(field_bytes) == r['metadata'][field+'_sha256']
        table[n] = (x, r)
    assert set(table) == set(index['records'][kind])
    return table

types = record_table('complete-types.jsonl', 'types', 'type')
bodies = record_table('complete-definition-bodies.jsonl', 'definition_bodies', 'body')
private = sorted(n for n, (t, _) in types.items() if t['private'])
assert len(private) == 209
assert set(n for n, (b, _) in bodies.items() if b['private']) == set(private)

source = {}
notations = {}
for p in (PACKET/'source/JainFirst/Unconditional/CylindricalContinuationEnergy').glob('*.lean'):
    m = 'JainFirst.Unconditional.CylindricalContinuationEnergy.'+p.stem
    text = p.read_text()
    source[m] = {'path': str(p.relative_to(PACKET/'source')), **descriptor(p)}
    records = {}
    for mat in re.finditer(r'^local notation "([^"]+)" => (.*(?:\n[ \t]+[^\n]*)*)', text, re.M):
        symbol, rhs = mat[1], mat[2]
        assert symbol not in records
        records[symbol] = {'symbol': symbol, 'rhs': rhs,
                           'line': text.count('\n', 0, mat.start())+1,
                           'rhs_utf8_sha256': sha(rhs.encode())}
    notations[m] = records
assert sum(len(x) for x in notations.values()) == 73

parsers, macro_rows, unexpander_rows, rows = {}, [], [], []
footprints = defaultdict(set)
for n in private:
    t, tr = types[n]; b, br = bodies[n]
    assert t['kind'] == 'definition' and not t['exported'] and not t['required_public']
    assert t['level_parameters'] == [] and b['module'] == t['module']
    type_node = nodes[t['type_expr']['root']]
    assert type_node['ctor'] == 'const' and type_node['levels'] == []
    role = rawname(type_node['name'])
    assert role in ('Lean.Macro', 'Lean.ParserDescr', 'Lean.PrettyPrinter.Unexpander')
    ax = index['records']['axioms'][n]
    assert ax['metadata']['axioms'] == [] and ax['metadata']['unsafe'] is False
    assert ax['metadata']['partial'] is False and ax['metadata']['private'] is True
    original = ax['original_stdout']
    line = audit[original['byte_offset']:original['byte_offset']+original['bytes']]
    assert sha(line) == original['sha256']
    payload = line.split(b' ', 1)[1]
    assert sha(payload) == ax['json_payload_sha256']
    assert json.loads(payload) == ax['metadata']
    seen = reachable(b['body_expr']['root'])
    constants = sorted({rawname(nodes[k]['name']) for k in seen if nodes[k]['ctor'] == 'const'})
    footprints[role].update(constants)
    row = {'name': n, 'module': t['module'], 'role': role,
           'type_root': t['type_expr']['root'], 'body_root': b['body_expr']['root'],
           'type_payload_sha256': tr['json_payload_sha256'],
           'body_payload_sha256': br['json_payload_sha256'],
           'type_utf8_sha256': tr['metadata']['type_sha256'],
           'body_utf8_sha256': br['metadata']['body_sha256'],
           'type_original_stdout': tr['original_stdout'],
           'body_original_stdout': br['original_stdout'],
           'axiom_payload_sha256': ax['json_payload_sha256'],
           'axiom_original_stdout': ax['original_stdout'],
           'recursive_axioms': [], 'unsafe': False, 'partial': False,
           'body_reachable_nodes': len(seen), 'called_constants': constants}
    if role == 'Lean.ParserDescr':
        h, a = app(b['body_expr']['root'])
        assert h == 'Lean.ParserDescr.node' and len(a) == 3
        assert name(a[0]) == n and numeral(a[1]) == 1024
        sh, sa = app(a[2]); assert sh == 'Lean.ParserDescr.symbol' and len(sa) == 1
        token = literal(sa[0], 'strVal')
        assert token in notations[t['module']]
        row.update(symbol=token, priority=1024, source_notation=notations[t['module']][token])
        parsers[n] = row
    else:
        roots = syntax_roots(seen)
        assert len(roots) == 1, (n, roots)
        quoted = syntax(roots[0])
        row.update(quoted_syntax_root=roots[0], quoted_syntax=quoted)
        if role == 'Lean.Macro':
            guards = []
            for k in seen:
                h, a = app(k)
                if h == 'Lean.Syntax.isOfKind' and len(a) == 2:
                    guards.append(name(a[1]))
            assert len(guards) == 1
            row['parser'] = guards[0]
            row['quoted_text'] = leaves(quoted)
            row['quoted_identifiers'] = identifiers(quoted)
            macro_rows.append(row)
        else:
            assert quoted['kind'] == 'node' and len(quoted['children']) == 1
            child = quoted['children'][0]
            assert child['kind'] == 'atom'
            row['parser'] = quoted['syntax_kind']; row['symbol'] = child['text']
            patterns = defaultdict(set)
            for k in seen:
                h, a = app(k)
                if h in ('Lean.Syntax.isOfKind', 'Lean.Syntax.matchesIdent') and len(a) == 2:
                    patterns[h].add(name(a[1]))
                elif h in ('Lean.Syntax.matchesNull',) and len(a) == 2:
                    patterns[h].add(numeral(a[1]))
                elif h == 'Lean.Syntax.matchesLit':
                    # Fully applied literal checks include a syntax kind and spelling.
                    if len(a) == 3:
                        patterns[h].add((name(a[1]), literal(a[2], 'strVal')))
            row['pattern_predicates'] = {key: sorted(value) for key, value in sorted(patterns.items())}
            unexpander_rows.append(row)
    rows.append(row)

assert len(parsers) == 73 and len(macro_rows) == 73 and len(unexpander_rows) == 63
for row in macro_rows:
    parser = parsers[row['parser']]
    assert parser['module'] == row['module']
    rhs = parser['source_notation']['rhs']
    assert stripspace(row['quoted_text']) == stripspace(rhs), (row['name'], row['quoted_text'], rhs)
    row['symbol'] = parser['symbol']
    row['source_notation'] = parser['source_notation']
    row['source_rhs_quotation_match'] = True
    for ident in row['quoted_identifiers']:
        assert ident['text'] == ident['quoted_name']
        for resolution in ident['preresolved']:
            if resolution['kind'] == 'namespace':
                assert resolution['name'] in {z['name'] for z in ident['preresolved'] if z['kind'] == 'decl'}
                continue
            assert resolution['kind'] == 'decl'
            rn = resolution['name']
            if '._@.' in rn:
                assert re.fullmatch(re.escape(ident['text']) + r'\._@\.' +
                                    re.escape(row['module']) + r'\.\d+\._hygCtx\._hyg\.\d+', rn)
for row in unexpander_rows:
    parser = parsers[row['parser']]
    assert parser['module'] == row['module'] and parser['symbol'] == row['symbol']
    row['source_notation'] = parser['source_notation']
    row['exact_output_notation_match'] = True
assert len({r['parser'] for r in macro_rows}) == 73
assert len({r['parser'] for r in unexpander_rows}) == 63
assert {(r['module'], r['symbol']) for r in parsers.values()} == {
    (m, symbol) for m, ns in notations.items() for symbol in ns}

def canonical_body(row):
    """Structural equivalence, retaining all literals/constants except named holes.

    Binder display names are discarded (de Bruijn indices are retained). Source
    module-specific private parser Names are replaced by their checked token.
    Macro quotations already compared in full are replaced by one explicit hole.
    """
    macro = row['role'] == 'Lean.Macro'
    @lru_cache(None)
    def visit(k):
        if macro and k == row['quoted_syntax_root']:
            return sha(b'["individually-reviewed-quotation"]')
        h, a = app(k)
        if h.startswith('Lean.Name.'):
            try: closed_name = name(k)
            except (AssertionError, ValueError): closed_name = None
            if closed_name in parsers:
                token = 'own-parser' if macro else parsers[closed_name]['symbol']
                assert parsers[closed_name]['module'] == row['module']
                return sha(json.dumps(['checked-local-parser', token], ensure_ascii=True).encode())
        n = dict(nodes[k]); del n['id']
        if n['ctor'] in ('lam', 'forallE', 'letE'): del n['name']
        for child in CHILDREN.get(n['ctor'], ()):
            n[child] = visit(n[child])
        return sha(json.dumps(n, ensure_ascii=True, sort_keys=True, separators=(',', ':')).encode())
    return visit(row['body_root'])

groups = defaultdict(list)
for row in macro_rows+unexpander_rows:
    row['structural_template_sha256'] = canonical_body(row)
    groups[(row['role'], row['structural_template_sha256'])].append(row['name'])
assert len({r['structural_template_sha256'] for r in macro_rows}) == 1
assert len({r['structural_template_sha256'] for r in unexpander_rows}) == 17

def verify_action_control(row):
    macro = row['role'] == 'Lean.Macro'
    monad = 'Lean.MacroM' if macro else 'Lean.PrettyPrinter.UnexpandM'
    terminal_roots = defaultdict(set)
    inspected = set()
    def walk(k):
        if k in inspected: return
        inspected.add(k)
        n = nodes[k]
        if n['ctor'] == 'letE':
            walk(n['body']); return
        h, a = app(k)
        if h == 'ite' and len(a) == 5:
            walk(a[3]); walk(a[4]); return
        if h == 'cond' and len(a) == 4:
            assert not macro
            walk(a[2]); walk(a[3]); return
        if h == 'Bind.bind' and len(a) == 6:
            assert app(a[0]) == (monad, ())
            ah, aa = app(a[4])
            assert ah in ('Lean.MonadRef.mkInfoFromRefPos',
                          'Lean.MonadQuotation.getCurrMacroScope',
                          'Lean.MonadQuotation.getContext')
            assert nodes[a[5]]['ctor'] == 'lam'
            walk(nodes[a[5]]['body']); return
        if h == 'Lean.withRef' and len(a) == 6:
            assert not macro and app(a[0]) == (monad, ())
            walk(a[5]); return
        if h == 'Pure.pure' and len(a) == 4:
            assert app(a[0]) == (monad, ())
            rh, ra = app(a[3]); assert rh == 'Lean.TSyntax.raw' and len(ra) == 2
            mh, ma = app(ra[1]); assert mh == 'Lean.TSyntax.mk' and len(ma) == 2
            assert ma[1] == row['quoted_syntax_root']
            terminal_roots['pure_checked_syntax'].add(k); return
        if h == 'MonadExcept.throw' and len(a) == 5:
            assert app(a[1]) == (monad, ())
            expected = 'Lean.Macro.Exception.unsupportedSyntax' if macro else 'Unit.unit'
            assert app(a[4]) == (expected, ())
            terminal_roots['throw_'+expected].add(k); return
        raise AssertionError(('unexpected control action', row['name'], k, h, a))
    root = nodes[row['body_root']]
    assert root['ctor'] == 'lam'
    walk(root['body'])
    assert len(terminal_roots) == 2
    assert len(terminal_roots['pure_checked_syntax']) == 1
    row['control_terminals'] = {key: sorted(value) for key, value in sorted(terminal_roots.items())}

for row in macro_rows+unexpander_rows:
    verify_action_control(row)

# Intermediate output for independent human semantic inspection before a PASS report.
inspection = {'counts': dict(Counter(row['role'] for row in rows)),
              'footprints': {key: sorted(value) for key, value in sorted(footprints.items())},
              'sources': source, 'records': rows,
              'structural_groups': [{'role': role, 'sha256': digest, 'members': names}
                                    for (role, digest), names in sorted(groups.items())]}
Path(__file__).with_name('inspection.json').write_text(json.dumps(inspection, ensure_ascii=True, indent=2)+'\n')
print(json.dumps({'status': 'complete raw row binding and quotation comparison passed',
                  'counts': inspection['counts'],
                  'inspection': str(Path(__file__).with_name('inspection.json'))}))
