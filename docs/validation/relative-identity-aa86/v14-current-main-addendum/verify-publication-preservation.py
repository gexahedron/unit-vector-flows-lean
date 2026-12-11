from pathlib import Path
import json, copy, hashlib, collections

root = Path('/workspace/library-files/jain-aa86-publication-exporter')
dpath = root / 'rebind-d1cf-f0a'
delta = json.loads((dpath / 'metadata-delta.json').read_bytes())
old = json.loads((root / 'historical-approved-delta.json').read_bytes())
author = json.loads((dpath / 'publication-rebind.json').read_bytes())
base = root / 'current-main-d1cf'
cand = dpath / 'candidate'
target = delta['action']
def sha(data): return hashlib.sha256(data).hexdigest()
def blob(data): return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

assert sha((dpath / 'metadata-delta.json').read_bytes()) == 'b69da047a666b8d3be6747ab87e3b618931da436eec1fc8a8ed986a5776c8382'
assert delta['publicationSourceCommit'] == 'f0a6370c0fe1309db9546f3b8bb7f18c386032fd'
assert delta['publicationSourceTree'] == '9cea0a2935b7d6cc6e5f4cdb2c92b584a19af91a'
assert delta['baselineMain'] == 'd1cf2d300aa274b477404feb7015d54a418ae919'
assert delta['protectedActionFields'] == old['protectedActionFields']
assert delta['sourceSha256Additions'] == old['sourceSha256Additions']
assert len(delta['sourceSha256Additions']) == 16
assert delta['candidateAction'] == dict(old['candidateAction'], evidence=old['candidateAction']['evidence'].replace(old['publicationSourceCommit'], delta['publicationSourceCommit']))
assert delta['candidateActiveReview'] == dict(old['candidateActiveReview'], nodeSha256=delta['candidateActiveReview']['nodeSha256'])
assert delta['candidateAction']['conditionalOn'] == old['candidateAction']['conditionalOn']
assert len(delta['candidateAction']['conditionalOn']) == 1
assert delta['candidateAction']['conditionalOn'][0]['node'] == 'continuation-analysis--parameter-sections'

before, after, bindings = {}, {}, []
for path, pin in delta['baselineBindings'].items():
    raw0, raw1 = (base / path).read_bytes(), (cand / path).read_bytes()
    assert sha(raw0) == pin['sha256'] and blob(raw0) == pin['gitBlob'] and len(raw0) == pin['bytes']
    out = author['exactMetadataOutputs'][path]
    assert sha(raw1) == out['sha256'] and blob(raw1) == out['gitBlob'] and len(raw1) == out['bytes']
    before[path], after[path] = json.loads(raw0), json.loads(raw1)
    bindings.append({'path': path, 'before': pin, 'after': out})

restored, peer_counts = copy.deepcopy(after), {}
for path in ['blueprint/milestones.json', 'blueprint/atomic/catalogue.json']:
    a, b = before[path], after[path]
    assert [n['id'] for n in a['nodes']] == [n['id'] for n in b['nodes']]
    indices = [i for i, n in enumerate(a['nodes']) if n['id'] == target]
    assert len(indices) == 1
    index = indices[0]
    n0, n1 = a['nodes'][index], b['nodes'][index]
    assert n1 == delta['candidateAction']
    changed = {k for k in set(n0) | set(n1) if n0.get(k) != n1.get(k)}
    assert changed == {'status', 'files', 'evidence', 'conditionalOn'}
    assert all(n0[k] == n1[k] for k in delta['protectedActionFields'])
    assert all(x == y for i, (x, y) in enumerate(zip(a['nodes'], b['nodes'])) if i != index)
    restored[path]['nodes'][index] = copy.deepcopy(n0)
    peer_counts[path] = len(a['nodes']) - 1

packet, section = delta['candidateSourceEvidencePacket'], delta['candidateAuditSection']
assert packet['key'] == section['key'] == 'relativeIdentityRegularityAA86'
cpath, apath = 'blueprint/atomic/catalogue.json', 'blueprint/evidence/complete-source-audit.json'
assert packet['key'] not in before[cpath]['sourceEvidence']
assert after[cpath]['sourceEvidence'][packet['key']] == packet['value']
del restored[cpath]['sourceEvidence'][packet['key']]
a0, a1, ar = before[apath], after[apath], restored[apath]
assert section['key'] not in a0 and a1[section['key']] == section['value']
del ar[section['key']]
assert a1['activeContracts'][target] == delta['candidateActiveReview']
ar['activeContracts'][target] = copy.deepcopy(a0['activeContracts'][target])
assert not set(delta['sourceSha256Additions']) & set(a0['sourceSha256'])
for path, expected in delta['sourceSha256Additions'].items():
    assert a1['sourceSha256'][path] == expected
    del ar['sourceSha256'][path]
assert a0['statusCounts'] == delta['rebind']['existingAuditStatusCounts'] == {'proved': 611, 'open': 112, 'conditional': 10}
ar['statusCounts'] = copy.deepcopy(a0['statusCounts'])
assert restored == before

m0, m1 = before['blueprint/milestones.json'], after['blueprint/milestones.json']
counts0 = dict(collections.Counter(n['status'] for n in m0['nodes']))
counts1 = dict(collections.Counter(n['status'] for n in m1['nodes']))
assert counts0 == delta['statusCounts']['before'] == {'proved': 612, 'open': 111, 'conditional': 10}
assert counts1 == delta['statusCounts']['after'] == a1['statusCounts'] == {'proved': 612, 'open': 110, 'conditional': 11}
edges0 = [(n['id'], need) for n in m0['nodes'] for need in n['needs']]
edges1 = [(n['id'], need) for n in m1['nodes'] for need in n['needs']]
assert edges0 == edges1 and len(edges1) == 1875 and len(m1['nodes']) == 733
for path, pin in delta['currentFrozenInputs'].items():
    raw = (base / path).read_bytes()
    assert sha(raw) == pin['sha256'] and blob(raw) == pin['gitBlob']
assert len(delta['currentFrozenInputs']) == 4

report = {
    'schema': 1, 'verdict': 'passed-independent-current-three-file-preservation-review',
    'sourceCommit': delta['publicationSourceCommit'], 'baselineMain': delta['baselineMain'],
    'deltaSha256': sha((dpath / 'metadata-delta.json').read_bytes()),
    'expectedMetadataTree': '5d9010644d295b6aaf7ebbb4df64437c77d166d3',
    'metadataBindings': bindings, 'peerNodeCountsPreserved': peer_counts,
    'peerActiveContractsPreserved': len(a0['activeContracts']) - 1,
    'existingSourceEvidencePacketsPreserved': len(before[cpath]['sourceEvidence']),
    'existingSourceHashEntriesPreserved': len(a0['sourceSha256']), 'newSourceHashes': 16,
    'ownedEvidencePacketAndAuditSectionUseValue': True,
    'wholeObjectInverseRecoversAllThreeBaselines': True,
    'protectedActionFields': delta['protectedActionFields'],
    'orderedNeedsUnchanged': delta['candidateAction']['needs'],
    'soleConditionalInput': 'continuation-analysis--parameter-sections',
    'sourceCheckCountUnchanged': len(delta['candidateActiveReview']['sourceChecks']),
    'acceptedCompiledSourcesAndChecksUnchanged': True,
    'currentGraphNodes': 733, 'identicalOrderedArrows': 1875,
    'nodeDerivedCountsBefore': counts0, 'nodeDerivedCountsAfter': counts1,
    'inheritedAuditCountsBefore': a0['statusCounts'],
    'inheritedAuditCountLagExplicitlyCorrected': True,
    'allFourCurrentFrozenInputsPreserved': True,
    'ordinaryBuilderRun': False, 'activeCheckoutOrRefModified': False}
raw = (json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode()
out = root / 'current-main-addendum' / 'publication-preservation-f0a637.json'
out.write_bytes(raw)
print(json.dumps({'path': str(out), 'bytes': len(raw), 'sha256': sha(raw), 'gitBlob': blob(raw), 'peerCounts': peer_counts}))
