#!/usr/bin/env python3
"""Independent graph accounting for the three exact native-disc corollaries.

This never edits the active blueprint and does not invoke an author migration,
layout engine, compiler or source-acceptance verifier.
"""
import collections
import json
from pathlib import Path
import subprocess

BASE = '1d8a17ec916043f8c7684540c8d99a6339b47725'
REMOVED = {
    'face-pregluing--disc-corrections',
    'collar-coverage--disc-native-continuity',
    'collar-coverage--disc-recovery-smoothing',
}
raw = subprocess.check_output(['git', 'show', BASE + ':blueprint/milestones.json'])
data = json.loads(raw)
old = {node['id']: node for node in data['nodes']}
new = {key: json.loads(json.dumps(node)) for key, node in old.items() if key not in REMOVED}


def expand(key):
    if key not in REMOVED:
        return [key]
    return list(dict.fromkeys(child for dependency in old[key]['needs'] for child in expand(dependency)))


changed = []
for key, node in new.items():
    node['needs'] = list(dict.fromkeys(child for dependency in node['needs'] for child in expand(dependency)))
    if node != old[key]:
        changed.append(key)


def closure(nodes, key, active=None, seen=None):
    active = set() if active is None else active
    seen = set() if seen is None else seen
    assert key in nodes, ('dangling', key)
    assert key not in active, ('cycle', key)
    if key in seen:
        return seen
    active.add(key)
    for dependency in nodes[key]['needs']:
        closure(nodes, dependency, active, seen)
    active.remove(key)
    seen.add(key)
    return seen


assert all(old[key]['status'] == 'open' for key in REMOVED)
assert closure(new, data['meta']['proofRoot']) == new.keys()
for key in new:
    assert (closure(old, key) - REMOVED) <= closure(new, key)
    assert new[key]['status'] == old[key]['status']
    for condition in new[key].get('conditionalOn', []):
        assert condition['node'] not in REMOVED
        assert condition['node'] in new[key]['needs']

report = {
    'baseCommit': BASE,
    'before': dict(collections.Counter(node['status'] for node in old.values())),
    'after': dict(collections.Counter(node['status'] for node in new.values())),
    'removedOpen': sorted(REMOVED),
    'newActions': [],
    'survivingStatusChanges': [],
    'changedConsumers': changed,
    'replacementNeedsBeforeAnyTransitiveReduction': {key: new[key]['needs'] for key in changed},
    'allPriorSurvivingPrerequisitesRetained': True,
    'dagAndExactTargetClosure': True,
    'remainingNodes': len(new),
    'arrowsBeforeOptionalTransitiveReduction': sum(len(node['needs']) for node in new.values()),
    'scope': 'Independent structural accounting for direct mathematical deductions; no active edit or new Lean acceptance.',
}
assert report['before'] == {'proved': 615, 'open': 146, 'conditional': 10}
assert report['after'] == {'proved': 615, 'open': 143, 'conditional': 10}
Path(__file__).with_name('graph-check.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({key: value for key, value in report.items() if key != 'replacementNeedsBeforeAnyTransitiveReduction'}, indent=2))
