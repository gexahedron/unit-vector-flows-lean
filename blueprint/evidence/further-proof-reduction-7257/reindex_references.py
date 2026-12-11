"""Reindex manuscript page windows without changing active blueprint bindings.

Adapted from the earlier paper-cofinal reindex script. All writes are directed
to the explicit output directory; no repository source is modified.
"""
from argparse import ArgumentParser
from copy import deepcopy
from pathlib import Path
import hashlib
import json
import re
import unicodedata

import fitz


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def norm(text):
    return ''.join(character for character in unicodedata.normalize('NFKD', text).casefold()
                   if character.isalnum())


def labels(path):
    pattern = r'\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{(\d+)\}'
    return {name: {'number': number, 'page': int(page)}
            for name, number, page in re.findall(pattern, path.read_text())
            if not name.endswith('@cref')}


def extract(pdf):
    with fitz.open(pdf) as document:
        pages = [page.get_text() for page in document]
    normalized = [norm(page) for page in pages]
    bodies = []
    for number, page in enumerate(pages, 1):
        lines = page.splitlines()
        # Remove only the two known alternating running heads and page number.
        while lines and norm(lines[0]) in {str(number), 'aislop', 'graphpuzzlesii2' + str(number)}:
            lines.pop(0)
        bodies.append(norm('\n'.join(lines)))
    return pages, normalized, bodies


def search_matches(needle, normalized, bodies):
    hits = [{'page': number, 'endPage': number, 'kind': 'within-page normalized exact search'}
            for number, page in enumerate(normalized, 1) if needle in page]
    if hits:
        return hits
    return [{'page': index + 1, 'endPage': index + 2,
             'kind': 'normalized exact search across adjacent page bodies'}
            for index in range(len(bodies) - 1) if needle in bodies[index] + bodies[index + 1]]


def choose(matches, expected, identifier, edition):
    if not matches:
        raise AssertionError(f'No {edition} PDF search match: {identifier}')
    ranked = sorted(matches, key=lambda match: (abs(match['page'] - expected), match['page']))
    if len(ranked) > 1 and abs(ranked[0]['page'] - expected) == abs(ranked[1]['page'] - expected):
        raise AssertionError(f'Ambiguous {edition} PDF search match: {identifier}: {matches}, expected {expected}')
    return ranked[0]


parser = ArgumentParser()
parser.add_argument('--current', type=Path, required=True)
parser.add_argument('--baseline', type=Path, required=True)
parser.add_argument('--milestones', type=Path, required=True)
parser.add_argument('--tex', type=Path, required=True)
parser.add_argument('--old-pdf', type=Path, required=True)
parser.add_argument('--pdf', type=Path, required=True)
parser.add_argument('--old-aux', type=Path, required=True)
parser.add_argument('--aux', type=Path, required=True)
parser.add_argument('--build-provenance', type=Path, required=True)
parser.add_argument('--output-dir', type=Path, required=True)
parser.add_argument('--baseline-commit', default='0de5c122393fa1a0a7ad9e4b5f973a2b122d461c')
parser.add_argument('--edition', default=(
    'Manuscript revised 10 December 2026, including cofinal collars, continuous '
    'correction families, recovery-energy conservation and the boundary atlas '
    'on the original topology'))
arguments = parser.parse_args()
arguments.output_dir.mkdir(parents=True, exist_ok=True)

source = json.loads(arguments.current.read_text())
baseline = json.loads(arguments.baseline.read_text())
milestones = json.loads(arguments.milestones.read_text())
active_ids = {node['id'] for node in milestones['nodes']}
assert len(active_ids) == 722
assert set(source['nodes']) == active_ids
assert len(source['references']) == 118
assert source['references'] == baseline['references'], 'Input definitions already differ from the pinned baseline'

provenance = json.loads(arguments.build_provenance.read_text())
assert provenance['exitCode'] == 0
assert provenance['texSha256'] == sha(arguments.tex)
assert provenance['pdfSha256'] == sha(arguments.pdf)
old_labels, new_labels = labels(arguments.old_aux), labels(arguments.aux)
assert len(old_labels) == len(new_labels) == 73
assert old_labels.keys() == new_labels.keys()
assert {key: value['number'] for key, value in old_labels.items()} == {
    key: value['number'] for key, value in new_labels.items()}

old_pages, old_normalized, old_bodies = extract(arguments.old_pdf)
pages, normalized, bodies = extract(arguments.pdf)
result = deepcopy(source)
locations = []
for identifier, record in result['references'].items():
    if record['source'] != 'manuscript':
        continue
    needle = norm(record['search'])
    assert needle
    tex_label = record.get('texLabel')
    assert tex_label in old_labels and tex_label in new_labels, (identifier, tex_label)
    old_matches = search_matches(needle, old_normalized, old_bodies)
    old_expected = (record['page'] + record['endPage']) / 2
    old_match = choose(old_matches, old_expected, identifier, 'old')
    assert record['page'] <= old_match['page'] <= record['endPage'], (identifier, old_match)
    matches = search_matches(needle, normalized, bodies)
    label_shift = new_labels[tex_label]['page'] - old_labels[tex_label]['page']
    expected = old_match['page'] + label_shift
    match = choose(matches, expected, identifier, 'new')

    # Preserve the old window's extent and the matched phrase's position within
    # it. In particular, do not collapse multi-page argument windows to +/-1.
    shift = match['page'] - old_match['page']
    before = {'page': record['page'], 'endPage': record['endPage']}
    after = {'page': max(1, record['page'] + shift),
             'endPage': min(len(pages), record['endPage'] + shift)}
    if match['endPage'] > after['endPage']:
        after['endPage'] = match['endPage']
    assert after['page'] <= match['page'] <= match['endPage'] <= after['endPage']
    record.update(after)
    locations.append({
        'id': identifier, 'search': record['search'], 'location': record.get('location'),
        'texLabel': tex_label, 'oldCompiledLabel': old_labels[tex_label],
        'newCompiledLabel': new_labels[tex_label],
        'oldMatches': old_matches, 'oldSelectedMatch': old_match,
        'newMatches': matches, 'newSelectedMatch': match,
        'expectedPageFromOldMatchAndCompiledLabel': expected,
        'pageShiftFromExactSearch': shift, 'before': before, 'after': after,
    })

assert len(locations) == 88
for identifier, record in result['references'].items():
    original = source['references'][identifier]
    assert {key: value for key, value in record.items() if key not in {'page', 'endPage'}} == {
        key: value for key, value in original.items() if key not in {'page', 'endPage'}}
    if original['source'] != 'manuscript':
        assert record == original

result['sources']['manuscript'].update({
    'edition': arguments.edition,
    'pages': len(pages),
    'sha256': sha(arguments.pdf),
    'texSha256': sha(arguments.tex),
})
assert result['nodes'] == source['nodes']
assert result['description'] == source['description']
for identifier, record in source['sources'].items():
    if identifier != 'manuscript':
        assert result['sources'][identifier] == record
assert {key: value for key, value in result['sources']['manuscript'].items()
        if key not in {'edition', 'pages', 'sha256', 'texSha256'}} == {
    key: value for key, value in source['sources']['manuscript'].items()
    if key not in {'edition', 'pages', 'sha256', 'texSha256'}}

output = arguments.output_dir / 'final-math-references.json'
output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
review = {
    'baselineCommit': arguments.baseline_commit,
    'currentInputReferencesSha256': sha(arguments.current),
    'baselineReferencesSha256': sha(arguments.baseline),
    'texSha256': sha(arguments.tex), 'pdfSha256': sha(arguments.pdf),
    'oldPdfSha256': sha(arguments.old_pdf),
    'oldAuxSha256': sha(arguments.old_aux), 'newAuxSha256': sha(arguments.aux),
    'buildProvenanceSha256': sha(arguments.build_provenance),
    'oldPages': len(old_pages), 'pages': len(pages),
    'referenceCount': len(result['references']), 'manuscriptSearchCount': len(locations),
    'allManuscriptSearchesMatched': True, 'unmatched': [],
    'unchangedLabelCount': len(new_labels), 'labelNamesAndNumbersUnchanged': True,
    'searchLocationNotesAndAllOtherReferenceFieldsUnchanged': True,
    'externalReferenceDefinitionsUnchanged': True,
    'externalSourceDefinitionsUnchanged': True,
    'currentActiveNodeBindingsPreserved': True, 'activeBindingCount': len(result['nodes']),
    'baselineActiveBindingsWereNotReintroduced': True,
    'pageWindowPolicy': 'Translate each existing window by the exact phrase displacement, preserving its extent; expand only to include an adjacent-page match.',
    'changedPageWindowCount': sum(row['before'] != row['after'] for row in locations),
    'allChosenSearchSpansInsideNewWindows': True,
    'outputSha256': sha(output),
    'locations': locations,
}
(arguments.output_dir / 'reference-reindex-review.json').write_text(
    json.dumps(review, ensure_ascii=False, indent=2) + '\n')
(arguments.output_dir / 'extracted-final-paper-pages.json').write_text(
    json.dumps(pages, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({
    'output': str(output), 'outputSha256': sha(output),
    'pages': len(pages), 'texSha256': sha(arguments.tex), 'pdfSha256': sha(arguments.pdf),
    'referenceDefinitions': len(result['references']), 'matchedManuscriptSearches': len(locations),
    'activeBindingsPreserved': len(result['nodes']), 'labelsAndNumbersUnchanged': len(new_labels),
    'changedPageWindows': review['changedPageWindowCount'],
    'multiHitReferences': [row['id'] for row in locations if len(row['newMatches']) > 1],
    'crossPageReferences': [row['id'] for row in locations if row['newSelectedMatch']['endPage'] != row['newSelectedMatch']['page']],
}, indent=2))
