from pathlib import Path
import copy, difflib, hashlib, json, re, subprocess

ROOT = Path('/tmp/jain-native-merge-check-440d')
BASE = '13c29c8c9b0a1e640124e35d07032774952cd8a3'
OURS = '4fc843ec9d2f84183fd33a174795425c4cffac22'
THEIRS = '188fe6093c418124f56034e20da6e59f71b024e6'
ACTION = 'continuation-maps--breaking-native-continuity'
KEY = 'continuationNativeContinuity440d'
PATHS = ['blueprint/atomic/catalogue.json', 'blueprint/evidence/complete-source-audit.json']
EXPECTED = {
 'base': ['dba9200f29b3af3188183d924ecddd7639dc5f75', '047c14f5fb6523d8d8b9f01aa5cc69e50c93cbe4'],
 'ours': ['74c0a0f84063a6a19432bc8ba4fd01be6b982e73', '5b4c8d26b748e5f612190aeef11277b4ec4b0d2c'],
 'theirs': ['f083e5c4416123a328c999e53ca5b41455f49f16', '12630a71bc7396124ae3632b76f5d2d39f94ead4'],
}

class ExactInt(int):
    def __new__(cls, token):
        value = super().__new__(cls, token)
        value.token = token
        return value

class ExactFloat(str):
    pass

def load(raw):
    def pairs(values):
        out = {}
        for key, value in values:
            assert key not in out, ('duplicate key', key)
            out[key] = value
        return out
    return json.loads(raw, parse_int=ExactInt, parse_float=ExactFloat,
                      object_pairs_hook=pairs)

def dump(value, level=0):
    if isinstance(value, ExactFloat): return str(value)
    if isinstance(value, ExactInt): return value.token
    if value is None: return 'null'
    if value is True: return 'true'
    if value is False: return 'false'
    if isinstance(value, str): return json.dumps(value, ensure_ascii=False)
    if isinstance(value, int): return str(value)
    indent = '  ' * level
    sub = indent + '  '
    if isinstance(value, list):
        return '[]' if not value else '[\n' + ',\n'.join(
            sub + dump(v, level + 1) for v in value) + '\n' + indent + ']'
    if isinstance(value, dict):
        return '{}' if not value else '{\n' + ',\n'.join(
            sub + json.dumps(k, ensure_ascii=False) + ': ' + dump(v, level + 1)
            for k, v in value.items()) + '\n' + indent + '}'
    raise TypeError(type(value))

def encode(value): return (dump(value) + '\n').encode('utf-8')
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def identity(raw): return {'bytes': len(raw), 'sha256': sha(raw), 'gitBlob': blob(raw)}

def numbers(value, path=()):
    if isinstance(value, ExactInt): return {path: value.token}
    if isinstance(value, ExactFloat): return {path: str(value)}
    if isinstance(value, (str, bool)) or value is None: return {}
    if isinstance(value, int): return {path: str(value)}
    result = {}
    if isinstance(value, list):
        entries = enumerate(value)
    elif isinstance(value, dict):
        entries = value.items()
    else:
        raise TypeError(type(value))
    for key, item in entries:
        result.update(numbers(item, path + (key,)))
    return result

def node_pos(value):
    positions = [i for i, node in enumerate(value['nodes']) if node['id'] == ACTION]
    assert len(positions) == 1
    return positions[0]

def canonical_node(node):
    return sha(json.dumps({k: v for k, v in node.items() if k not in {
        'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'
    }}, ensure_ascii=False, sort_keys=True).encode())

def changes(a, b, path=()):
    if type(a) is not type(b): return [path]
    if isinstance(a, dict):
        out = []
        for key in a.keys() | b.keys():
            out.extend([path + (key,)] if key not in a or key not in b
                       else changes(a[key], b[key], path + (key,)))
        return out
    if isinstance(a, list):
        if len(a) != len(b): return [path]
        return [p for i, (x, y) in enumerate(zip(a, b)) for p in changes(x, y, path + (i,))]
    return [] if a == b else [path]

raw = {name: {path: (ROOT / name / path).read_bytes() for path in PATHS}
       for name in EXPECTED}
data = {name: {path: load(raw[name][path]) for path in PATHS} for name in EXPECTED}
for name in EXPECTED:
    for path, expected in zip(PATHS, EXPECTED[name]):
        assert blob(raw[name][path]) == expected, (name, path)
        assert encode(data[name][path]) == raw[name][path], ('roundtrip', name, path)

bc, ba = (data['base'][p] for p in PATHS)
oc, oa = (data['ours'][p] for p in PATHS)
tc, ta = (data['theirs'][p] for p in PATHS)
bi, oi, ti = node_pos(bc), node_pos(oc), node_pos(tc)
assert bi == oi == ti
assert tc['nodes'][ti] == bc['nodes'][bi]
assert canonical_node(bc['nodes'][bi]) == '4cbf908a3f6bd51bdb64d9fde5d63e3526d3ed51d943632d011cebca429b798a'
assert canonical_node(oc['nodes'][oi]) == '0508c7dbf1f07aff685d8096dd88d045ab98b2460a79564db2889750d689f525'
assert {k for k in bc['nodes'][bi].keys() | oc['nodes'][oi].keys()
        if bc['nodes'][bi].get(k) != oc['nodes'][oi].get(k)} == {
            'status', 'files', 'evidence', 'conditionalOn'}
assert oc['nodes'][oi]['status'] == 'conditional'
assert KEY not in tc['sourceEvidence'] and KEY not in ta
assert ACTION not in ta['activeContracts']
assert oc['sourceEvidence'][KEY] == oa[KEY]
support = oc['sourceEvidence'][KEY]
assert support['supportOnly']['activeSupport'] == []
assert support['supportOnly']['activeObligationReductionCredit'] == 0
assert len(support['preservedContractReview']['sourceChecks']) == 27
assert len(support['records']) == 9
assert all(row['activeSupport'] == [] for row in support['records'])

added_sources = {k: v for k, v in oa['sourceSha256'].items() if k not in ba['sourceSha256']}
assert len(added_sources) == 9
assert all(k.startswith('JainFirst/Unconditional/ContinuationNativeContinuity/')
           and k.endswith('.lean') for k in added_sources)
assert not (added_sources.keys() & ta['sourceSha256'].keys())
undo_ours_c, undo_ours_a = copy.deepcopy(oc), copy.deepcopy(oa)
undo_ours_c['nodes'][oi] = copy.deepcopy(bc['nodes'][bi])
del undo_ours_c['sourceEvidence'][KEY]
del undo_ours_a[KEY]
for key in added_sources: del undo_ours_a['sourceSha256'][key]
assert encode(undo_ours_c) == raw['base'][PATHS[0]]
assert encode(undo_ours_a) == raw['base'][PATHS[1]]

merged_c, merged_a = copy.deepcopy(tc), copy.deepcopy(ta)
merged_c['nodes'][ti] = copy.deepcopy(oc['nodes'][oi])
# Insert only our new map keys before the unchanged existing order. This avoids
# another simultaneous-append collision; it does not reorder any peer entry.
merged_c['sourceEvidence'] = {KEY: copy.deepcopy(support), **merged_c['sourceEvidence']}
merged_a = {KEY: copy.deepcopy(support), **merged_a}
merged_a['sourceSha256'] = {**added_sources, **merged_a['sourceSha256']}
merged = {PATHS[0]: merged_c, PATHS[1]: merged_a}

undo_c, undo_a = copy.deepcopy(merged_c), copy.deepcopy(merged_a)
undo_c['nodes'][ti] = copy.deepcopy(tc['nodes'][ti])
del undo_c['sourceEvidence'][KEY]
del undo_a[KEY]
for key in added_sources: del undo_a['sourceSha256'][key]
assert encode(undo_c) == raw['theirs'][PATHS[0]]
assert encode(undo_a) == raw['theirs'][PATHS[1]]
assert merged_c['sourceEvidence'][KEY] == oc['sourceEvidence'][KEY]
assert merged_a[KEY] == oa[KEY]
assert merged_a['activeContracts'] == ta['activeContracts']
assert merged_a['statusCounts'] == ta['statusCounts']
assert merged_c['sourceEvidence']['relativeIdentityRegularityAA86'] == tc['sourceEvidence']['relativeIdentityRegularityAA86']
assert merged_a['relativeIdentityRegularityAA86'] == ta['relativeIdentityRegularityAA86']

packet = load((ROOT / 'exact-splices.json').read_bytes())
packet['base'] = THEIRS
packet['warning'] = ('Apply only to the exact reviewed current-main preimages and verify every '
 'before/after byte count, SHA-256 and Git blob. UTF-16 offsets refer to the exact original '
 'decoded text. This lossless reconciliation preserves peer PR205, all original numeric '
 'tokens, activeContracts and statusCounts. Milestones, decisions, historical pruning '
 'files, every other tree path and all geometry/rendered outputs remain unchanged.')
packet['files'] = []
numeric_report = {}
for path in PATHS:
    old = raw['theirs'][path].decode('utf-8')
    new_raw = encode(merged[path]); new = new_raw.decode('utf-8')
    dest = ROOT / 'merged' / path
    dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(new_raw)
    before_tokens, after_tokens = numbers(data['theirs'][path]), numbers(merged[path])
    assert all(after_tokens.get(k) == v for k, v in before_tokens.items())
    numeric_report[path] = {'originalTokens': len(before_tokens),
                            'changedOrRemovedOriginalTokens': 0,
                            'newTokens': len(after_tokens) - len(before_tokens)}
    a, b = re.split(r'(?<=,)|(?<=\n)', old), re.split(r'(?<=,)|(?<=\n)', new)
    ai, bj = [0], [0]
    for token in a: ai.append(ai[-1] + len(token))
    for token in b: bj.append(bj[-1] + len(token))
    edits, cp_edits = [], []
    for tag, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=True).get_opcodes():
        if tag == 'equal': continue
        start, end = ai[i], ai[j]
        replacement = new[bj[k]:bj[l]]
        edits.append({'startUtf16': len(old[:start].encode('utf-16-le')) // 2,
                      'endUtf16': len(old[:end].encode('utf-16-le')) // 2,
                      'beforeSha256': sha(old[start:end].encode('utf-8')),
                      'replacement': replacement})
        cp_edits.append((start, end, replacement))
    check = old
    for start, end, replacement in reversed(cp_edits): check = check[:start] + replacement + check[end:]
    assert check == new
    before, after = identity(raw['theirs'][path]), identity(new_raw)
    packet['files'].append({'path': path, 'beforeBytes': before['bytes'],
        'beforeSha256': before['sha256'], 'beforeGitBlob': before['gitBlob'],
        **after, 'changed': True, 'edits': edits})

packet_raw = encode(packet)
assert len(packet_raw) < 100000
(ROOT / 'merged-exact-splices.json').write_bytes(packet_raw)
peer_changes = {path: sorted(['.'.join(map(str, p)) for p in changes(data['base'][path], data['theirs'][path])])
                for path in PATHS}
report = {
 'schema': 'jain-440d-preserved-support-lossless-merge/v1',
 'base': BASE, 'ours': OURS, 'currentMain': THEIRS,
 'scope': 'two JSON paths only; no live node or status change, no obligation reduction credit',
 'inputs': {name: {path: identity(raw[name][path]) for path in PATHS} for name in raw},
 'outputs': {path: identity(encode(merged[path])) for path in PATHS},
 'packet': identity(packet_raw),
 'oursOriginalChangeVerifiedByExactUndo': True,
 'allCurrentMainBytesReproducedByExactUndo': True,
 'peerDeltaFromCommonBase': peer_changes,
 'allPeerExistingMapOrderPreserved': True,
 'newMapPlacement': 'Only our added support keys and nine added source hashes are inserted before existing keys. Every existing entry retains its relative order and exact value.',
 'numericTokens': numeric_report,
 'nativeRecordCopiedExactlyFromReviewedOurs': True,
 'nativeSupportPacketCopiedExactlyFromReviewedOurs': True,
 'nativePreservedNodeDigest': canonical_node(merged_c['nodes'][ti]),
 'originalNeeds': merged_c['nodes'][ti]['needs'],
 'originalStatementsAndAssumptionsUnchanged': True,
 'addedSourceSha256': added_sources,
 'sourceChecks': 27,
 'currentStatusCountsPreserved': ta['statusCounts'],
 'currentActiveNodeCountPreserved': ta['activeNodeCount'],
 'currentActiveEdgeCountPreserved': ta['activeEdgeCount'],
 'activeContractsUnchanged': True,
 'peerIdentityFacePacketUnchanged': True,
 'allOtherCatalogueNodesUnchanged': len(tc['nodes']) - 1,
 'allOtherTreePaths': 'Not read for modification and not included in this packet; they must remain the exact current-main tree when publication is prepared.',
 'build': 'No new builder or Lean execution. Previously accepted support-only builder result is retained; current-main live/rendered files are untouched.',
 'publication': 'Prepared locally only. No ref mutation or large blob upload.'
}
(ROOT / 'merge-resolution-report.json').write_bytes(encode(report))
print(json.dumps({'outputs': report['outputs'], 'packet': report['packet'],
                  'numericTokens': numeric_report, 'peerDelta': peer_changes,
                  'report': identity(encode(report))}, indent=2))
