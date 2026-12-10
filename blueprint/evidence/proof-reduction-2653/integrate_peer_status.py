#!/usr/bin/env python3
"""Preserve the reviewed reduction and the separately accepted PR182 status."""
import copy
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

OURS = '5e92d71752b7b4e128fc378b41a4bde5fdfb9549'
PEER = '7dc2df90075fd297673899d85bc28714c3cb6067'
ID = 'capped-weights--continuation-moving-track-labels'
ROOT = Path.cwd()
NAMES = ['blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
         'blueprint/evidence/complete-source-audit.json']

def need(value, message):
    if not value:
        raise RuntimeError(message)

def original(rev, name):
    return subprocess.check_output(['git', 'show', rev + ':' + name], cwd=ROOT)

def main():
    current = {}
    peer = {}
    for name in NAMES:
        raw = (ROOT / name).read_bytes()
        need(raw == original(OURS, name), 'Reviewed reduction input drift: ' + name)
        current[name] = json.loads(raw)
        peer[name] = json.loads(original(PEER, name))
    old = copy.deepcopy(current)
    for name in NAMES[:2]:
        candidates = [n for n in peer[name]['nodes'] if n['id'] == ID]
        need(len(candidates) == 1, 'Peer labels record is not unique')
        target = candidates[0]
        nodes = current[name]['nodes']
        indices = [i for i, n in enumerate(nodes) if n['id'] == ID]
        need(len(indices) == 1, 'Original labels record is not unique')
        index = indices[0]
        before = nodes[index]
        need(before['status'] == 'open' and target['status'] == 'proved', 'Wrong promotion')
        changed = {k for k in before.keys() | target.keys() if before.get(k) != target.get(k)}
        need(changed == {'status', 'files', 'evidence'}, 'Peer changed mathematical inputs')
        need(before['statement'] == target['statement'] and before['needs'] == target['needs'],
             'Peer statement/prerequisites drift')
        nodes[index] = copy.deepcopy(target)
    nodes = current[NAMES[0]]['nodes']
    counts = dict(Counter(n['status'] for n in nodes))
    need(len(nodes) == 770 and sum(len(n['needs']) for n in nodes) == 2110, 'Graph drift')
    need(counts == {'proved': 616, 'open': 144, 'conditional': 10}, 'Wrong integrated counts')
    need(not any(n['id'] == 'collar-coverage--disc-collar-parameter-limit' for n in nodes),
         'Retired obligation was reintroduced')
    indexed = {n['id']: n for n in nodes}
    need(all(indexed[d]['status'] == 'proved' for d in indexed[ID]['needs']),
         'An original labels prerequisite is unfinished')
    audit = current[NAMES[2]]
    peer_audit = peer[NAMES[2]]
    audit['activeContracts'][ID] = copy.deepcopy(peer_audit['activeContracts'][ID])
    audit['continuationMovingLabelsB376'] = copy.deepcopy(peer_audit['continuationMovingLabelsB376'])
    added = set()
    for name, digest in peer_audit['sourceSha256'].items():
        if name in audit['sourceSha256']:
            need(audit['sourceSha256'][name] == digest, 'Conflicting source identity: ' + name)
        else:
            added.add(name)
            need(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest,
                 'New source identity mismatch: ' + name)
            audit['sourceSha256'][name] = digest
    expected = {'JainFirst/Unconditional/ContinuationMovingCoefficientLabels/OriginalContract.lean',
                'JainFirst/Unconditional/ContinuationMovingCoefficientLabels/Audit.lean'}
    need(added == expected, 'Unexpected additional source bindings')
    audit['statusCounts'] = counts
    need(audit['activeNodeCount'] == 770 and audit['activeEdgeCount'] == 2110, 'Audit graph drift')
    need(len(audit['sourceSha256']) == 3144, 'Wrong number of source bindings')
    need(audit['v2ObligationReduction2653'] == old[NAMES[2]]['v2ObligationReduction2653'],
         'Original reduction receipt changed')
    for key, record in old[NAMES[2]]['activeContracts'].items():
        if key != ID:
            need(audit['activeContracts'][key] == record, 'Unrelated review changed: ' + key)
    for name in NAMES:
        (ROOT / name).write_text(json.dumps(current[name], ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'integratedPeer': PEER, 'preservedReduction': OURS,
                      'onlyChangedAction': ID, 'counts': counts, 'nodes': 770,
                      'arrows': 2110, 'sourceBindings': 3144}, indent=2))

if __name__ == '__main__':
    main()
