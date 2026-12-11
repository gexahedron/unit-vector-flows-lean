#!/usr/bin/env python3
"""Prepare the exact seven-deduction migration; do not mutate the graph."""
import json
from collections import Counter
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
D = ROOT / 'blueprint/evidence/proof-reduction-6309'
BASE = '5540b7a7cd6707adc3952da36af914702e7d9579'
data = json.loads(subprocess.check_output(['git', 'show', BASE + ':blueprint/milestones.json'], cwd=ROOT))
old = {n['id']: n for n in data['nodes']}
binding = json.loads((D / 'homotopy-source-bindings.json').read_text())
assert binding['reviewedCommit'] == '87902d293203e075fdf8d377aa7db3c0acc51da7'
# New integration parent retains every reviewed generic source exactly.
for source in binding['sources']:
    path = source['path']
    assert (ROOT/path).read_bytes() == subprocess.check_output(['git','show',binding['reviewedCommit']+':'+path],cwd=ROOT)
    assert (ROOT/path).read_bytes() == subprocess.check_output(['git','show',BASE+':'+path],cwd=ROOT)
prefix = 'continuation-homotopies--'
groups = {
    'composition-coordinates': 'coordinates',
    'end-breaking-coordinates': 'coordinates',
    'composition-neck-continuous-frames': 'frames',
    'end-breaking-neck-continuous-frames': 'frames',
    'composition-source-identifications': 'frames',
    'end-breaking-source-identifications': 'frames',
    'end-breaking-phase-slice': 'phase',
}
reasons = {
    'coordinates': 'The common natural tube has a compact-feature uniform inverse. The full tangent trace planes give the reverse boundary traces; actual endpoint jets and the inverse derivative identity give membership in the original weighted source. The actual parameter and all original tube/readout data are preserved. No small weighted Sobolev norm is assumed.',
    'frames': 'Choose the explicit canonical splice once at the original Open uniform-frame producer: fixed common-chord anchor for composition, fixed central midpoint for end breaking. Generic joint splice smoothness, full component/transport derivative tails, exact exterior formulas and compact-window estimates give the full uniform first feature jet. The generic projector constructor supplies the original weighted gauges and all six coefficient profiles. No derivative-continuity premise is added.',
    'phase': 'Exact off-window canonical frame ratios and the natural common readout identify the WHOLE original fibre balls with a fixed reference tube. The actual relative shear is identity there for every sigma. The normalized physical test therefore pulls back for every regional state to the same nonzero linear functional, continuous in dual norm under the original gauges.',
}
retired = {prefix + k for k in groups}
reviews = ['coordinates-independent-review.md', 'homotopy-frames-source-review.md',
           'frames-phase-independent-review.md', 'root-review.md',
           'external-reuse-review.md', 'homotopy-source-bindings.json']
reviews = ['blueprint/evidence/proof-reduction-6309/' + p for p in reviews]
spec = {
    'schema': 1, 'baseline': BASE, 'sourceReviewBaseline': binding['reviewedCommit'],
    'baselineCounts': {'nodes': len(old), **{s: sum(n['status'] == s for n in old.values()) for s in ('proved', 'open', 'conditional')}},
    'targetCounts': {'nodes': len(old)-7, 'proved': sum(n['status']=='proved' for n in old.values()), 'open': sum(n['status']=='open' for n in old.values())-7, 'conditional': sum(n['status']=='conditional' for n in old.values())},
    'retirements': {}, 'reviews': reviews, 'consumers': {},
    'inheritedTextPremises': [], 'constructionChoices': {},
    'evidenceReplacements': {}, 'preserve': sorted(k for k,n in old.items() if n['status'] != 'proved' and k not in retired),
}
for short, group in groups.items():
    key = prefix + short
    spec['retirements'][key] = {
        'status': 'open', 'reason': reasons[group], 'suppliers': old[key]['needs'],
        'review': reviews[0 if group == 'coordinates' else 1],
    }
    spec['inheritedTextPremises'].append({
        'source': key, 'field': 'assumptions', 'text': old[key]['assumptions'],
        'targets': ['cylindrical-comparison--identify-end-complexes'],
        'prefix': 'Original scope and requirements from ' + key + ', now discharged by the reviewed deduction or preserved through its unchanged original suppliers (verbatim; not an additional premise): ',
    })

for kind, choice in [('composition', 'composition'), ('end-breaking', 'endBreaking')]:
    key = prefix + kind + '-uniform-frames'
    spec['constructionChoices'][key] = {'evidence': binding['initialConstructionChoices'][choice]}
    old_phrase = 'The family H_{τ,c} is the Open action continuation-analysis--parameter-data (held by another session); its published candidate is'
    if old_phrase in old[key]['evidence']:
        spec['evidenceReplacements'][key] = [{
            'old': old_phrase,
            'new': 'The relative family H_{τ,c} is supplied by the Proved action continuation-analysis--parameter-data; its retained moving constructor is',
        }]

changed = {k for k,n in old.items() if k not in retired and retired & set(n['needs'])}
changed.update(spec['constructionChoices'])
changed.add('cylindrical-comparison--identify-end-complexes')
for key in sorted(changed):
    relevant = {groups[k.removeprefix(prefix)] for k in old[key]['needs'] if k in retired}
    if key in spec['constructionChoices'] or key == 'cylindrical-comparison--identify-end-complexes':
        relevant = set(groups.values())
    checks = {}
    for group in sorted(relevant):
        for check in binding['groups'][group]['sourceChecks']:
            checks[(check['path'], check['declaration'])] = check
    evidence = ('The seven original H coordinate/frame/gauge/phase applications have the explicit same-object deductions in blueprint/evidence/proof-reduction-6309/. '
                'Every original unproved supplier remains; the surviving statement, assumptions, weight, full chords, native residual and selected witnesses are unchanged. '
                'The composition frame uses the fixed matching chord, not its varying midpoint. Full matrix jets, all six gauge profiles, reverse traces and whole-radius phase equality are proved by the listed generic formulas, not assumed in the uniform-frame action. '
                'All later uses retain the one originally constructed tube and gauge family. No full-H wrapper compilation or status promotion is claimed by this deduction.')
    spec['consumers'][key] = {'evidence': evidence, 'sourceChecks': list(checks.values())}

(D / 'spec.json').write_text(json.dumps(spec, ensure_ascii=False, indent=2)+'\n')
print(json.dumps({'retirements':len(retired),'consumers':len(changed),'before':spec['baselineCounts'],'after':spec['targetCounts']},indent=2))
