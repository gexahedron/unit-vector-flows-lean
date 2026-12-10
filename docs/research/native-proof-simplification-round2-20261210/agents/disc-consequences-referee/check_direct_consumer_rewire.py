#!/usr/bin/env python3
"""Independently simulate exact equation/energy source inlining; no active edit."""
import collections
from functools import lru_cache
import json
from pathlib import Path

INPUT = Path('blueprint/milestones.json')
old = {node['id']: node for node in json.loads(INPUT.read_text())['nodes']}
new = {key: json.loads(json.dumps(node)) for key, node in old.items()}
C = 'face-pregluing--disc-coherent-corrections'
S = 'face-pregluing--disc-coherent-smooth-recovery'
P = 'face-pregluing--disc-coherent-physical-equation'
E = 'face-pregluing--disc-coherent-finite-energy'
CLASS = 'collar-coverage--disc-class-addition'
JETS = 'collar-coverage--disc-physical-jets'
INJ = 'collar-coverage--disc-injectivity'
new[CLASS]['needs'] = [S]
new[JETS]['needs'] = [P]
new[INJ]['needs'] = list(dict.fromkeys(old[INJ]['needs'] + [E]))


def ancestry(nodes):
    visiting = set()
    @lru_cache(None)
    def run(key):
        assert key in nodes, ('dangling', key)
        assert key not in visiting, ('cycle', key)
        visiting.add(key)
        result = frozenset(nodes[key]['needs']) | frozenset().union(*(run(d) for d in nodes[key]['needs']))
        visiting.remove(key)
        return result
    return run


a, b = ancestry(old), ancestry(new)
assert new.keys() == old.keys()
assert b('target') | {'target'} == new.keys()
assert new[P] == old[P] and new[E] == old[E]
assert old[P]['status'] == old[E]['status'] == 'conditional'
old_open = {key for key, node in old.items() if node['status'] == 'open'}
lost = {}
for key in old:
    assert new[key]['status'] == old[key]['status']
    missing = a(key) - b(key)
    assert not (missing & old_open), (key, 'lost Open prerequisites', sorted(missing & old_open))
    assert missing <= {P, E}, (key, 'lost something beyond checked equation/energy applications', sorted(missing))
    if missing:
        lost[key] = sorted(missing)
for key in [CLASS, JETS]:
    assert {C, S, 'nonlinear-estimates--disc-physical-coefficients',
            'nonlinear-estimates--disc-uniform-frames',
            'nonlinear-estimates--disc-value-control',
            'local-index-gluing--disc-face-index'} <= b(key)
assert E in new[INJ]['needs'] and P in b(INJ)

result = {
    'result': 'PASS',
    'currentCandidateCounts': dict(collections.Counter(node['status'] for node in old.values())),
    'proposedCounts': dict(collections.Counter(node['status'] for node in new.values())),
    'nodeCountUnchanged': len(new),
    'replacementNeeds': {key: new[key]['needs'] for key in [CLASS, JETS, INJ]},
    'bothConditionalRecordsUnchanged': True,
    'everyPriorOpenPrerequisitePreservedForEveryNode': True,
    'onlyLostAncestorsAreTheseInlinedCheckedApplications': [P, E],
    'nodesLosingCheckedApplicationAncestors': lost,
    'exactTargetClosureAndDag': True,
    'newActionOrStatusPromotion': False,
    'scope': 'Independent source-level rewire simulation. Does not edit the graph or run a layout/compiler/builder.',
}
Path(__file__).with_name('direct-consumer-rewire.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
