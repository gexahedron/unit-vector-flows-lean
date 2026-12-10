#!/usr/bin/env python3
"""Revalidate the exact compiled paper against the final active node bindings.

This does not relabel the old successful TeX run as a run on a later graph.
It requires the identical reviewed TeX/PDF bytes and checks the current graph,
every preserved node binding, and every manuscript search independently.
"""
import copy
import hashlib
import json
import subprocess
import unicodedata
from pathlib import Path
import fitz

ROOT = Path(__file__).resolve().parents[3]
D = Path(__file__).resolve().parent
spec = json.loads((D / 'spec.json').read_text())
base = spec['baseline']
sha = lambda b: hashlib.sha256(b).hexdigest()
encoded = lambda x: json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()
baseline_bytes = lambda p: subprocess.check_output(['git', 'show', base + ':' + p], cwd=ROOT)
norm = lambda t: ''.join(c for c in unicodedata.normalize('NFKD', t).casefold() if c.isalnum())

build_raw = (D / 'paper/build-provenance.json').read_bytes()
build = json.loads(build_raw)
basis = json.loads((D / 'paper/compiled-reference-data.json').read_text())
assert sha(build_raw) == basis['successfulBuildReceiptSha256']
assert sha(build_raw) == '433b47a2e800268a5f0208e7efe59f2a1078fd191a5b18c561bfea1f6dc06342'
assert build['baseline'] == '57721fb0fd8483fda57451baae12a994f5db7b20'
assert build['texSha256'] == 'b9d30b20a53eacae5590d3f79ac821c6db4243016da343b9ebfdad45f75b150e'
assert build['pdfSha256'] == '977e186199badde35e02b8d1995171f1ee1a59ab7b4f88e197024d8360de609f'
assert build['exitCode'] == 0 and build['allOldLabelsPreserved']
assert build['allManuscriptSearchesMatched']
assert build['activeBindings'] == 679, 'Preserve the actual original build scope'
assert not build['baselineOverfullBoxesPt'] and not build['revisedOverfullBoxesPt']
assert not build['spansOutsidePage']

ref_path = ROOT / 'blueprint/math-references.json'
data = json.loads(ref_path.read_text())
original = json.loads(baseline_bytes('blueprint/math-references.json'))
active = {n['id'] for n in json.loads((ROOT / 'blueprint/milestones.json').read_text())['nodes']}
assert set(data['nodes']) == active
assert active == set(basis['nodeBindingSha256']) - set(spec['retirements'])
for key, value in data['nodes'].items():
    assert sha(encoded(value)) == basis['nodeBindingSha256'][key], ('changed original binding', key)
    assert value == original['nodes'][key]
assert data['description'] == original['description']
assert set(data['references']) == set(original['references'])
assert set(data['sources']) == set(original['sources'])

for key, value in data['sources'].items():
    if key != 'manuscript':
        assert value == original['sources'][key]
        assert sha(encoded(value)) == basis['nonManuscriptSourcesSha256'][key]
for key, value in data['references'].items():
    if value['source'] != 'manuscript':
        assert value == original['references'][key]
        assert sha(encoded(value)) == basis['nonManuscriptReferencesSha256'][key]

source = basis['compiledManuscriptSource']
tex = ROOT / source['tex']
pdf = ROOT / source['path']
assert sha(tex.read_bytes()) == build['texSha256'] == source['texSha256']
assert sha(pdf.read_bytes()) == build['pdfSha256'] == source['sha256']
assert sha(baseline_bytes(source['tex'])) == build['oldTexSha256']
assert sha(baseline_bytes(source['path'])) == build['oldPdfSha256']
with fitz.open(pdf) as doc:
    pages = [page.get_text() for page in doc]
assert len(pages) == build['pages'] == 66
normalized, bodies = [norm(p) for p in pages], []
for number, page in enumerate(pages, 1):
    lines = page.splitlines()
    while lines and norm(lines[0]) in {str(number), 'aislop', 'graphpuzzlesii2' + str(number)}:
        lines.pop(0)
    bodies.append(norm('\n'.join(lines)))

searches = []
for key, ref in basis['compiledManuscriptReferences'].items():
    assert ref['source'] == original['references'][key]['source'] == 'manuscript'
    old_immutable = {k: v for k, v in original['references'][key].items() if k not in {'page', 'endPage', 'location'}}
    new_immutable = {k: v for k, v in ref.items() if k not in {'page', 'endPage', 'location'}}
    assert old_immutable == new_immutable, ('changed search or reference contract', key)
    needle = norm(ref['search'])
    found = [{'page': i, 'endPage': i} for i, body in enumerate(normalized, 1) if needle in body]
    if not found:
        found = [{'page': i + 1, 'endPage': i + 2} for i in range(len(bodies) - 1)
                 if needle in bodies[i] + bodies[i + 1]]
    expected_end = ref.get('endPage', ref['page'])
    in_reference = [hit for hit in found if ref['page'] <= hit['page'] and hit['endPage'] <= expected_end]
    assert in_reference, (key, ref, found)
    searches.append({'id': key, 'page': ref['page'], 'endPage': expected_end,
                     'actualMatchesInReferenceRange': in_reference, 'matched': True})
    data['references'][key] = copy.deepcopy(ref)
assert len(searches) == build['manuscriptSearchCount'] == 88
data['sources']['manuscript'] = copy.deepcopy(source)
ref_path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')

receipt = {
    'schema': 1,
    'decision': 'PASS',
    'integrationBaseline': base,
    'scope': 'Fresh final active-node and PDF-reference validation of the identical already compiled and visually reviewed paper; no new TeX compilation claimed.',
    'originalSuccessfulBuildBaseline': build['baseline'],
    'originalSuccessfulBuildActiveBindings': build['activeBindings'],
    'originalSuccessfulBuildReceiptSha256': sha(build_raw),
    'texSha256': build['texSha256'],
    'pdfSha256': build['pdfSha256'],
    'activeBindings': len(active),
    'allSurvivingNodeBindingsUnchanged': True,
    'manuscriptSearchCount': len(searches),
    'allManuscriptSearchesMatched': True,
    'externalSourcesAndReferencesUnchanged': True,
    'finalReferencesSha256': sha(ref_path.read_bytes()),
    'milestonesSha256': sha((ROOT / 'blueprint/milestones.json').read_bytes()),
    'searches': searches,
}
(D / 'paper/integration-reference-validation.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({k: receipt[k] for k in ['decision', 'integrationBaseline', 'activeBindings', 'manuscriptSearchCount', 'texSha256', 'pdfSha256', 'finalReferencesSha256']}))
