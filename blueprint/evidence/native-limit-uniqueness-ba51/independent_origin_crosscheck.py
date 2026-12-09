"""Independent source/actual-origin cross-check; does not execute Lean or its producer checker."""
import collections
import hashlib
import json
from pathlib import Path
import re

base = Path(__file__).parent
artifact = base / 'artifact'
sources = artifact / 'verification-provenance/bound-sources'
run = next((artifact / 'runs').iterdir())
prefix = 'JainFirst.Unconditional.NativeLimitUniqueness.'
audit_path = sources / 'JainFirst/Unconditional/NativeLimitUniqueness/Audit.lean'
audit = audit_path.read_text()
manifest_path = sources / 'ci/lean/contributions/native-limit-uniqueness-20261209-ba51.json'
manifest = json.loads(manifest_path.read_text())
owners = manifest['roots']
assert len(owners) == len(set(owners)) == 28
assert manifest['audits'] == [prefix + 'Audit']

scope_text = audit.split('let scopes :', 1)[1].split('unless scopes.size', 1)[0]
scope_blocks = re.findall(r'\(`(JainFirst\.Unconditional\.NativeLimitUniqueness\.[A-Za-z0-9_]+), #\[(.*?)\]\)', scope_text, re.S)
scope_map = {}
for owner, block in scope_blocks:
    assert owner not in scope_map
    scope_map[owner] = dict(re.findall(r'\(`([^`\s,]+), "(theorem|definition)"\)', block))
assert set(scope_map) == set(owners)

source_heads = {}
for owner in owners:
    path = sources / (owner.replace('.', '/') + '.lean')
    text = path.read_text()
    assert 'public noncomputable section' in text or 'public section' in text
    assert 'namespace JainFirst.Unconditional.NativeLimitUniqueness' in text
    heads = {}
    for modifier, kind, name in re.findall(r'(?m)^((?:(?:public|private|noncomputable)\s+)*)(theorem|lemma|def|abbrev|structure|axiom|opaque)\s+([A-Za-z_][A-Za-z0-9_\'.]*)', text):
        if 'private' in modifier.split():
            continue
        assert kind in ('theorem', 'def'), (owner, name, kind)
        full = prefix + name
        assert full not in heads
        heads[full] = 'theorem' if kind == 'theorem' else 'definition'
    assert heads == scope_map[owner], (owner, heads.keys() ^ scope_map[owner].keys())
    source_heads.update({name: {'owner': owner, 'kind': kind} for name, kind in heads.items()})
assert len(source_heads) == 114
assert set(re.findall(r'(?m)^public import (JainFirst\.Unconditional\.NativeLimitUniqueness\.[A-Za-z0-9_]+)$', audit)) == set(owners)
assert set(re.findall(r'(?m)^import all (JainFirst\.Unconditional\.NativeLimitUniqueness\.[A-Za-z0-9_]+)$', audit)) == set(owners)

audit_log = run / ('logs/' + prefix + 'Audit.log')
rows, origin_rows, summaries = [], [], []
for line in audit_log.read_text().splitlines():
    if line.startswith('NATIVE_LIMIT_UNIQUENESS_AXIOMS '):
        rows.append(json.loads(line.split(' ', 1)[1]))
    elif line.startswith('NATIVE_LIMIT_UNIQUENENESS_'):
        raise AssertionError('Malformed marker')
    elif line.startswith('NATIVE_LIMIT_UNIQUENESS_ORIGIN '):
        origin_rows.append(json.loads(line.split(' ', 1)[1]))
    elif line.startswith('NATIVE_LIMIT_UNIQUENESS_SUMMARY '):
        summaries.append(json.loads(line.split(' ', 1)[1]))
    else:
        assert not line.strip(), ('Unexpected log content', line[:120])
assert len(summaries) == 1
assert len({r['name'] for r in rows}) == len(rows) == 183
assert len({r['module'] for r in origin_rows}) == len(origin_rows) == 28
assert {r['module'] for r in origin_rows} == set(owners)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for row in rows:
    assert row['module'] in owners
    assert row['private'] == row['name'].startswith('_private.')
    assert len(set(row['axioms'])) == len(row['axioms'])
    assert set(row['axioms']) <= allowed
    assert row['required_public'] == (row['name'] in source_heads)
    if row['required_public']:
        assert not row['private']
        assert source_heads[row['name']] == {'owner': row['module'], 'kind': row['kind']}
        assert isinstance(row['required_type'], str) and row['required_type'].startswith('Lean.Expr.')
    else:
        assert row['required_type'] is None
for row in origin_rows:
    declarations = [d for d in rows if d['module'] == row['module']]
    assert row['declarations'] == len(declarations)
    assert row['private'] == sum(d['private'] for d in declarations)
    assert row['required_public'] == len(scope_map[row['module']])
summary = summaries[0]
assert summary['declarations'] == len(rows)
assert summary['private'] == sum(r['private'] for r in rows) == 61
assert summary['required_public'] == sum(r['required_public'] for r in rows) == 114
assert summary['origins'] == len(owners)
assert set(summary['distinct_axioms']) == set().union(*(set(r['axioms']) for r in rows)) == allowed

def expression_parts(text, start=0, end=None):
    """Split the outer constructor and its balanced arguments in a Lean repr."""
    if end is None:
        end = len(text)
    while start < end and text[start].isspace():
        start += 1
    while start < end and text[end - 1].isspace():
        end -= 1
    if text[start] == '(':
        start += 1
        end -= 1
    result = []
    cursor = start
    while cursor < end:
        if text[cursor].isspace():
            cursor += 1
            continue
        begin = cursor
        if text[cursor] in '([':
            stack, quote, escape = [], False, False
            while cursor < end:
                ch = text[cursor]
                if quote:
                    if escape:
                        escape = False
                    elif ch == '\\':
                        escape = True
                    elif ch == '"':
                        quote = False
                elif ch == '"':
                    quote = True
                elif ch in '([':
                    stack.append(ch)
                elif ch in ')]':
                    assert stack and (stack.pop(), ch) in (('(', ')'), ('[', ']'))
                    if not stack:
                        cursor += 1
                        break
                cursor += 1
            assert not stack and not quote
        else:
            while cursor < end and not text[cursor].isspace():
                cursor += 1
        result.append((begin, cursor))
    return result

def unfold_app(text, span):
    arguments = []
    parts = expression_parts(text, *span)
    while text[slice(*parts[0])] == 'Lean.Expr.app':
        assert len(parts) == 3
        arguments.append(parts[2])
        parts = expression_parts(text, *parts[1])
    arguments.reverse()
    return parts, arguments

def inspect_contract(row):
    text = row['required_type']
    parts = expression_parts(text)
    binders = []
    while text[slice(*parts[0])] == 'Lean.Expr.forallE':
        assert len(parts) == 5
        name = text[slice(*parts[1])]
        if not name.startswith('`'):
            assert 'inst.' in name
            name = '<instance>'
        else:
            name = name[1:]
        binders.append({'name': name, 'type_span': parts[2], 'binder': text[slice(*parts[4])]})
        parts = expression_parts(text, *parts[3])
    final_span = (parts[0][0], parts[-1][1])
    head, args = unfold_app(text, final_span)
    assert text[slice(*head[0])] in ('Lean.Expr.const', 'Lean.Expr.sort')
    result_head = text[slice(*head[1])].removeprefix('`')
    info = {'name': row['name'], 'outer_binders': [b['name'] for b in binders], 'result_head': result_head}
    if row['name'].endswith(('_nativeConv_unique', '.nativeConv_unique')):
        assert result_head == 'Eq' and len(args) == 3
        targets = []
        for arg in args[-2:]:
            ps = expression_parts(text, *arg)
            assert text[slice(*ps[0])] == 'Lean.Expr.bvar'
            targets.append(binders[-1-int(text[slice(*ps[1])])]['name'])
        assert targets == ['c', "c'"]
        info['equality_targets'] = targets
        source_sequences = []
        native_targets = []
        for i, binder in enumerate(binders):
            if binder['name'] not in ('hc', "hc'"):
                continue
            bh, ba = unfold_app(text, binder['type_span'])
            assert text[slice(*bh[0])] == 'Lean.Expr.const'
            assert text[slice(*bh[1])] == '`JainFirst.Unconditional.Gluing.nativeConv'
            for span, destination in ((ba[-2], source_sequences), (ba[-1], native_targets)):
                p = expression_parts(text, *span)
                assert text[slice(*p[0])] == 'Lean.Expr.bvar'
                destination.append(binders[i-1-int(text[slice(*p[1])])]['name'])
        assert source_sequences == ['seq', 'seq']
        assert native_targets == ['c', "c'"]
        info['nativeConv_hypotheses'] = {'same_original_sequence': source_sequences, 'targets': native_targets}
    return info

contracts = []
for short, expected in (
    ('stage_nativeConv_uniqueness', ['V', 'E', '<instance>', '<instance>', '<instance>', 'G', 'φ', 'axes', 'ε', 'F', 'aL', 'P', 's']),
    ('base_nativeConv_uniqueness', ['V', 'E', '<instance>', '<instance>', '<instance>', 'G', 'φ', 'axes', 'ε', 'F', 'aL', 'P']),
    ('trine_nativeConv_uniqueness', ['ε', 'F', 'aL']),
):
    row = next(r for r in rows if r['name'] == prefix + short)
    info = inspect_contract(row)
    assert info['outer_binders'] == expected
    assert info['result_head'] == prefix + 'UnaryNativeLimitUniqueness'
    contracts.append(info)
for short in ('stage_nativeConv_unique', 'base_nativeConv_unique', 'trine_nativeConv_unique', 'nativeConv_unique'):
    contracts.append(inspect_contract(next(r for r in rows if r['name'] == prefix + short)))

sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
types = {r['name']: {'owner': r['module'], 'kind': r['kind'], 'required_type_sha256': hashlib.sha256(r['required_type'].encode()).hexdigest()} for r in rows if r['required_public']}
(base / 'required-public-type-digests.json').write_text(json.dumps(types, indent=2, sort_keys=True) + '\n')
report = {
    'schema': 'jain-ba51-independent-source-origin-contract-cross-review-v1',
    'proof_commit': '48d2cf79ff4e0394e1ade73797eb36e80d83b733',
    'proof_tree': '7b4ba263b3477a6b1f098ba7d4bd63df01865c9e',
    'producer_controller': '2a78f33cd8390049050510e39cf2f87b0e08fb75',
    'producer_run': 48268937741,
    'producer_job': 148181437046,
    'original_artifact_id': 16267725597,
    'original_artifact_sha256': sha(base / 'original-provider-artifact.zip'),
    'audit_source_sha256': sha(audit_path),
    'manifest_sha256': sha(manifest_path),
    'audit_log_sha256': sha(audit_log),
    'exhaustive_actual_origin_summary': summary,
    'source_public_inventory': 'All 114 explicit public theorem/definition names and kinds match their exact compiled owners and required Audit entries.',
    'recursive_axiom_rows': 'All 183 actual-origin rows, including 61 private rows, have only the three permitted standard Lean axioms.',
    'contract_inspection': contracts,
    'required_type_digests_sha256': sha(base / 'required-public-type-digests.json'),
    'limits': 'This independent structural and source review supplements the reviewed compiler-evidence checker and mathematical paper review. It does not assert the whole Jain conjecture or authorize merge.'
}
(base / 'independent-origin-contract-cross-review.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'summary': summary, 'contracts_inspected': len(contracts), 'report': str(base / 'independent-origin-contract-cross-review.json'), 'report_sha256': sha(base / 'independent-origin-contract-cross-review.json')}, indent=2))
