#!/usr/bin/env python3
"""Plan/apply the two reviewed conservation promotions after final acceptance.

This helper never compiles Lean, adopts compiler outputs, changes proof sources,
publishes to GitHub, or changes the mathematical graph/layout.  Without --apply
it validates the complete gate and prints the proposed metadata fingerprints.
The acceptance summary must first be authenticated and independently accepted by
the root/reviewer; a candidate-pass or a historical local checkpoint is rejected.
"""

from __future__ import annotations

import argparse
from collections import Counter
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile


DEFAULT_REPO = Path('/workspace/scratch/33b22a72589c/unit-vector-flows-lean')
KEY = 'nativeBaseLimitingConservation'
EVIDENCE_DIR = 'blueprint/evidence/native-base-limiting-conservation/'
ACCEPTANCE = EVIDENCE_DIR + 'acceptance.json'
REPORT = 'blueprint/evidence/native-base-limiting-conservation.md'
REVIEW = 'blueprint/evidence/native-base-limiting-conservation-review.md'
SOURCE_HEAD = '1cabafaff1e8a0c9833e419511dd08a774218a27'
IMPLEMENTATION_DIGEST = 'f04732fe70046d9fe18e126d1044e2930eceb9e45acf3662b14b73562f229a0a'
PREFIX = 'JainFirst/Pairwise/'
# The order is the reviewed ten-source fingerprint order, not alphabetical.
OWNED_HASHES = {
    PREFIX + 'NativeBaseStageLimitingIndexLocal.lean': '0d63c12906a66e026f219ada8afbdd880847f158aa93e3ac70143065b1c60c49',
    PREFIX + 'NativeBaseStageLimitingIndex.lean': '679a43f5968109e2175fe4ee8a5bede4ad59b9a7e76af0b74e11091e2cf463c7',
    PREFIX + 'NativeBaseStageLimitingFredholm.lean': '7b0f5c7ddee20f357490a78e1044f80d0a62cc3e57696a3995bde0795b95dfcb',
    PREFIX + 'NativeBaseStageLimitingSection.lean': '802aed8cf247dc95bc1076068805a98667a51a8a7119d6f90fb8be936a921a2c',
    PREFIX + 'NativeBaseStageLimitingSelection.lean': 'dcf6a3b142bed8eba9f37fbc82a52ffb57f5f4bdb15bf3101d7f4c476ee86500',
    PREFIX + 'NativeBaseStageLimitingProfiles.lean': 'a9ef547e7e288c9cd2a1515040475dc83254256ae72ed90f069c1bf4d32006c9',
    PREFIX + 'NativeBaseStageLimitingConservation.lean': 'f65b71bb6f5c27031f820cbcc27e88ed318c98d302e5fc9f65bb898153fa41ac',
    PREFIX + 'NativeAllStageLowDimConservation.lean': 'ece3e2777ad57fa250356a33fde1632289d336c872db43c6b37fb85a48544643',
    PREFIX + 'NativeBaseStageLimitingEnergyBound.lean': '27699af5a7dbbeff13ad31c7e0edb7f5cfe9b3b23aee2c81b020d8bfb594cf85',
    PREFIX + 'NativeAllStageLowDimConservationSelection.lean': 'ddcb79452cdc81267c9965609ae2fb605a8c6e2b9dccea1a37f07ea1607efe60',
    PREFIX + 'NativeBaseStageLimitingAudit.lean': '24d96ab246feac9905abf5a4673b7d7d567be7c4dc0a7d81c895eb249fe54fb1',
}
CONFIG_HASHES = {
    'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
    'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10',
    'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
}
COUNTS = {'closure': 11608, 'project': 3316, 'external': 8292,
          'strict': 11, 'source_replay': 14, 'forced_fresh': 21}
PROMOTED = ('energy-equality', 'class-stabilization')
WEIGHT = 'mixed-regularity--selected-weight'
UPDATED = (*PROMOTED, WEIGHT)
REVIEWED_NODE_HASHES = {
    'energy-equality': '77212b0161d4c6abb524a1258906baeb75c15c00347ed0f0ea0b7aa50b042883',
    'class-stabilization': 'a1d5ed0f8135ecd7ef7acf34e0211fbb9f590850bce001e1140fddc80d599351',
    WEIGHT: '4fa3689efeb8bc6ede0cd74a7f10aeddc34f5b39b876da8a5d013c88e137c8d9',
}
METADATA = (
    'blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
    'blueprint/evidence/complete-source-audit.json', 'README.md',
    'blueprint/README.md', 'leftover_plan.md', 'blueprint/coordination.md',
)
GENERATED = ('blueprint/index.html', 'blueprint/dependency_graph.svg',
             'blueprint/archived.html', 'blueprint/bundled.html')
MUTABLE = METADATA + GENERATED
PROTECTED = (
    'AGENTS.md', 'blueprint/build.py', 'blueprint/frozen.json',
    'blueprint/frozen_layout.json', 'blueprint/frozen.lock.json',
    'blueprint/layout_areas.json', 'blueprint/template.html',
    'blueprint/math-references.json', 'blueprint/atomic/manifest.json',
    'blueprint/atomic/decisions.json', 'blueprint/atomic/coverage.json',
)
BASE_NS = 'JainFirst.Pairwise.NativeBaseStageLimiting.'
ALL_NS = 'JainFirst.Pairwise.NativeAllStageLowDimConservation.'
DECLARATIONS = {
    'NativeBaseStageLimitingIndexLocal': (BASE_NS + 'exists_originalPacket_localIndexSystem_cap',),
    'NativeBaseStageLimitingIndex': (BASE_NS + 'base_energy_sub_sum_eq_pi_mul_index_defect', BASE_NS + 'base_fixedIndex_energy_eq'),
    'NativeBaseStageLimitingFredholm': (BASE_NS + 'exists_product_native_indexedSection',),
    'NativeBaseStageLimitingSection': (BASE_NS + 'selectedBaseSection_index',),
    'NativeBaseStageLimitingSelection': (BASE_NS + 'selectedWeightOrder_with_originalPacket_limitingIndex',),
    'NativeBaseStageLimitingProfiles': (BASE_NS + 'base_indexTwo_sequence_selected_profiles_critical',),
    'NativeBaseStageLimitingConservation': (BASE_NS + 'base_lowDim_selected_conservation',),
    'NativeAllStageLowDimConservation': (ALL_NS + 'retainedAllStageIndex_base_actual', ALL_NS + 'allStage_lowDim_selected_conservation'),
    'NativeBaseStageLimitingEnergyBound': (BASE_NS + 'base_fixedIndex_uniform_energy_bound', BASE_NS + 'base_orderedSelectedProfiles'),
    'NativeAllStageLowDimConservationSelection': (ALL_NS + 'allStage_orderedSelectedProfiles', ALL_NS + 'allStage_lowDim_conservation'),
    'NativeBaseStageLimitingAudit': ('run_cmd exhaustive actual-origin/export/kind/recursive-axiom audit',),
}
WEIGHT_SOURCES = tuple(PREFIX + name + '.lean' for name in (
    'NativeBaseStageLimitingIndexLocal', 'NativeBaseStageLimitingSelection',
    'NativeBaseStageLimitingAudit'))
SCOPE = (
    'Required original ordinary index-one/index-two energy and full integral-class '
    'conservation at every stage, including the base, on the same constructed '
    'ordered profiles and final subsequence. The base integer is realized by the '
    'retained actual full section derivative. Prescribed-chart index bridges, '
    'native-stratum/quotient attachment, exact-chart surjectivity, coherent collars, '
    'compactification, geometric boundary counts and the final Jain theorem retain '
    'their separate obligations.'
)
MATERIAL = (
    'One original OrdinaryStageFamily P, its original positive StageWeight, the '
    'LocalIndexSystem constructed at the same local datum and weight by the single '
    'initial selector, retained proper-stage regularity, full ordered chords and '
    'constant actual retained index one or two. Ordered profiles and their energy '
    'bound are constructed; energy/class conservation is a conclusion. No '
    'identification with a separately selected onto or prescribed base chart is supplied.'
)
REFERENCES = (
    ' Exact current-source hosted strict checks, the exhaustive actual-origin/public-head/'
    'declaration-kind/recursive-axiom audit and independent acceptance are recorded in '
    'evidence/native-base-limiting-conservation/acceptance.json; mathematical scope and '
    'same-witness review are in evidence/native-base-limiting-conservation.md and '
    'evidence/native-base-limiting-conservation-review.md.'
)
ENERGY_EVIDENCE = (
    'allStage_lowDim_conservation constructs complete original-energy conservation '
    'for every required fixed-index-one/index-two sequence of the same original '
    'ordinary-stage family, including P(∅). The base product proof sums the actual '
    'local source-minus-chain energy/index identities; selectedBaseSection_index '
    'and retainedAllStageIndex_base_actual realize its integer by an actual full '
    'original section derivative at the unchanged weight. The single initial '
    'selector constructs the local index system while retaining the entire original '
    'packet and all proper-stage/native-base conclusions. The all-stage fixed-index '
    'energy bound precedes the full chords and source sequence, and '
    'allStage_orderedSelectedProfiles constructs the original profiles. The '
    'allStage_lowDim_selected_conservation consumer retains those same profiles, '
    'full ends and centres; its one final restriction σ∘τ and optional actual '
    'boundary disc carry both energy and class conclusions. Every original source '
    'energy equals the sum of those profile energies and that optional disc area, '
    'with the full ordered convergence and all chart jets restricted literally. '
    'No limiting energy equality, mass budget, concentration exclusion, replacement '
    'datum or independently selected profiles are assumed. The construction does '
    'not identify the retained indexed base chart with a separate onto chart or '
    'prove native quotient/stratum coverage; those downstream attachments remain separate.'
) + REFERENCES
CLASS_EVIDENCE = (
    'allStage_lowDim_conservation and allStage_lowDim_selected_conservation prove '
    'eventual conservation of the full signed original polygonClass at every '
    'required ordinary stage, including P(∅), for the same fixed-index-one/index-two '
    'source sequences used in the energy theorem. One constructed ordered-profile '
    'family, one further subsequence τ and one optional actual boundary disc carry '
    'both conclusions. On σ∘τ the original class is eventually the sum of the '
    'unchanged principal classes and optionalDiscClass, the genuine original '
    'boundary-labelled disc class. Full chord paths, original weight, principal '
    'maps, restricted centres and ordered all-chart-jet convergence are retained. '
    'The base proof supplies the formerly missing product-stage conservation; the '
    'proper-stage branch consumes the existing unchanged theorem. The extraction '
    'wrapper constructs the needed profiles and energy bound rather than assuming '
    'a conservation identity or selected limit. No frame-choice equality, '
    'prescribed-chart index bridge, native compactification or boundary collar is inferred.'
) + REFERENCES
WEIGHT_EVIDENCE = (
    ' The additional selectedWeightOrder_with_originalPacket_limitingIndex theorem '
    'chooses the local index cap, normalized base-model cap and an arbitrary positive '
    'extra cap before invoking the original local selector once. It retains the '
    'complete OriginalLocalPacket, the same rate/δ/F/aL, every proper-stage '
    'StageWeight, native base nondegeneracy/admissibility and the pre-existing '
    'existential onto-chart conclusion, and constructs the LocalIndexSystem at '
    'that same datum and δ. It does not shrink an already selected weight, identify '
    'the indexed chart with an independently selected onto chart, or change this '
    'proper-stage action statement, assumptions, witnesses, prerequisites or status.'
) + REFERENCES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def digest_json(value):
    return digest_bytes(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def node_digest(node):
    generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return digest_json({k: v for k, v in node.items() if k not in generated})


def safe_path(repo, name):
    rel = PurePosixPath(name)
    require(not rel.is_absolute() and '..' not in rel.parts and str(rel) == name,
            'Invalid repository-relative path: ' + str(name))
    path = repo / name
    require(path.is_file() and not path.is_symlink() and path.resolve() == path,
            'Missing or indirect file: ' + name)
    return path


def sha(path):
    before = path.stat()
    result = digest_bytes(path.read_bytes())
    after = path.stat()
    require((before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_ino, after.st_size, after.st_mtime_ns),
            'File changed during hashing: ' + str(path))
    return result


def load_json(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(path.read_text(), object_pairs_hook=unique)


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def tracked_files(repo):
    return git(repo, 'ls-files', '-z').decode().rstrip('\0').split('\0')


def allowed_evidence_dirt(name):
    return name in {REPORT, REVIEW} or name.startswith(EVIDENCE_DIR)


def clean_baseline(repo, base, expected_head=None):
    require(re.fullmatch(r'[0-9a-f]{40}', base), 'Use the full integration base SHA')
    head = git(repo, 'rev-parse', 'HEAD').decode().strip()
    require(expected_head is None or head == expected_head,
            'The separately pinned proof HEAD changed; refresh and review first')
    ancestor = subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor', base, head],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(ancestor.returncode == 0, 'The upstream integration base is not an ancestor of proof HEAD')
    lean_diff = git(repo, 'diff', '--name-status', '-z', '--no-renames', base, head, '--', '*.lean').decode().split('\0')
    require(lean_diff[-1] == '' and len(lean_diff[:-1]) == 2 * len(OWNED_HASHES),
            'The proof branch does not contain exactly eleven Lean additions against upstream')
    lean_rows = list(zip(lean_diff[:-1:2], lean_diff[1:-1:2]))
    require(len({name for _, name in lean_rows}) == len(OWNED_HASHES)
            and {name for _, name in lean_rows} == set(OWNED_HASHES)
            and all(status == 'A' for status, _ in lean_rows),
            'Existing or parallel Lean sources differ from the upstream integration base')
    for row in git(repo, 'status', '--porcelain=v1', '-z', '--untracked-files=all').decode().split('\0'):
        if not row:
            continue
        require(len(row) >= 4 and not any(c in row[:2] for c in 'RC'),
                'Rename/copy or malformed status requires independent integration review')
        require(allowed_evidence_dirt(row[3:]),
                'Baseline has an unowned or shared-metadata change: ' + row)
    for name in MUTABLE:
        require(safe_path(repo, name).read_bytes() == git(repo, 'show', base + ':' + name),
                'Shared metadata/output baseline is not clean: ' + name)
    base_paper = set(filter(None, git(repo, 'ls-tree', '-r', '--name-only', '-z', base, '--', 'paper/').decode().split('\0')))
    current_paper = {p for p in tracked_files(repo) if p.startswith('paper/')}
    require(base_paper == current_paper, 'The paper file inventory differs from upstream')
    for name in set(PROTECTED) | set(CONFIG_HASHES) | base_paper:
        require(safe_path(repo, name).read_bytes() == git(repo, 'show', base + ':' + name),
                'Protected paper/geometry/configuration/helper bytes differ from upstream: ' + name)
    return head


def check_review_fingerprint(repo):
    text = safe_path(repo, REVIEW).read_text()
    heading = '## Reproducible ten-source fingerprint\n'
    require(text.count(heading) == 1, 'Missing or duplicate exact review fingerprint heading')
    section = text.split(heading, 1)[1].split('\n## ', 1)[0]
    require(section.count('| Order | Repository-relative path | SHA-256 |') == 1,
            'Missing or duplicate review fingerprint table')
    rows = re.findall(r'^\|[ \t]*\d+[ \t]*\|[^\n]*$', section, re.M)
    expected = [f'| {i} | `{name}` | `{sha(safe_path(repo, name))}` |'
                for i, name in enumerate(list(OWNED_HASHES)[:-1], 1)]
    require(rows == expected, 'The ordered ten numbered review hash rows differ from current source bytes')
    require(section.count('Aggregate digest:\n') == 1,
            'Missing or duplicate labelled aggregate inside the fingerprint section')
    aggregate = re.findall(r'^Aggregate digest:\n`([0-9a-f]{64})`\.\n', section, re.M)
    require(aggregate == [IMPLEMENTATION_DIGEST], 'The exact labelled review aggregate differs')


def acceptance_gate(repo, summary_path, summary_sha, base, proof_head):
    require(summary_path.resolve() == repo / ACCEPTANCE,
            'Use the final accepted evidence summary at ' + ACCEPTANCE)
    path = safe_path(repo, ACCEPTANCE)
    require(re.fullmatch(r'[0-9a-f]{64}', summary_sha) and sha(path) == summary_sha,
            'Acceptance summary differs from its independently pinned SHA-256')
    evidence = load_json(path)
    require(evidence['schema'] == 'gexahedron.base-conservation-accepted-integration/v1'
            and evidence['accepted'] is True,
            'Final independently accepted evidence is required; candidate-pass is insufficient')
    require(evidence['review_acceptance']['root'] is True
            and evidence['review_acceptance']['independent'] is True,
            'Both final root and independent acceptance are required')
    require(evidence['integration_base_sha'] == base,
            'Acceptance was not reviewed against this integration base')
    require(evidence['proof_source_commit'] == SOURCE_HEAD
            and evidence['implementation_digest'] == IMPLEMENTATION_DIGEST
            and evidence['owned_source_sha256'] == OWNED_HASHES,
            'The accepted eleven-source inventory/fingerprint differs')
    implementations = list(OWNED_HASHES)[:-1]
    fingerprint = digest_bytes(''.join(p + '\0' + OWNED_HASHES[p] + '\n'
                                      for p in implementations).encode())
    require(fingerprint == IMPLEMENTATION_DIGEST, 'Internal ten-source fingerprint is inconsistent')
    lane_sources = {str(p.relative_to(repo)) for pattern in
                    ('NativeBaseStageLimiting*.lean', 'NativeAllStageLowDimConservation*.lean')
                    for p in (repo / PREFIX).glob(pattern)}
    require(lane_sources == set(OWNED_HASHES), 'Unexpected/missing owned Lean addition')
    tracked = set(tracked_files(repo))
    require(set(OWNED_HASHES) <= tracked, 'An owned source is not tracked at the integration base')
    for name, digest in OWNED_HASHES.items():
        require(sha(safe_path(repo, name)) == digest, 'Owned source changed: ' + name)
    source = evidence['source_validation']
    require(source['status'] == 'pass'
            and len(source['project_source_sha256']) == COUNTS['project']
            and source['root_configuration_sha256'] == CONFIG_HASHES
            and source['integration_base_sha'] == base
            and source['final_checkout_head'] == proof_head,
            'Missing complete project-source/configuration validation')
    require(set(OWNED_HASHES) <= source['project_source_sha256'].keys(),
            'Current-source table omits an owned implementation/audit')
    for name, digest in {**source['project_source_sha256'], **CONFIG_HASHES}.items():
        require(re.fullmatch(r'[0-9a-f]{64}', digest), 'Invalid current-source digest')
        require(sha(safe_path(repo, name)) == digest,
                'Current integration source/configuration differs from accepted closure: ' + name)
    candidate = evidence['candidate_verification']
    require(candidate['verification_status'] == 'candidate-pass' and candidate['accepted'] is False
            and candidate['counts'] == COUNTS
            and candidate['proof_source_commit'] == SOURCE_HEAD
            and candidate['implementation_digest'] == IMPLEMENTATION_DIGEST,
            'Full hosted candidate verification is missing or has the wrong scope')
    require(re.fullmatch(r'[0-9a-f]{64}', candidate['source_dag_sha256'])
            and source['source_dag_sha256'] == candidate['source_dag_sha256'],
            'Missing or mismatched exact source DAG identity')
    audit = candidate['audit_summary']
    require(audit['origins'] == 10 and audit['required_public'] == 35
            and type(audit['declarations']) is int and audit['declarations'] >= 35
            and type(audit['private']) is int and 0 <= audit['private'] <= audit['declarations'] - 35
            and set(audit['distinct_axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
            and candidate['required_public_kinds_checked_in_frozen_lean_audit'] == 35,
            'Actual exhaustive audit counts/recursive axioms are incomplete')
    provider = evidence['provider_authentication']
    require(provider['status'] == 'pass'
            and provider['repository'] == 'gexahedron/unit-vector-flows-lean',
            'Authenticated GitHub provider identity is missing')
    for key in ('run_id', 'run_attempt', 'workflow_commit'):
        require(str(provider[key]) == str(candidate[key]), 'Provider/candidate identity differs: ' + key)
    require(re.fullmatch(r'[0-9a-f]{40}', provider['workflow_commit'])
            and str(provider['run_id']).isdigit() and str(provider['run_attempt']).isdigit()
            and int(provider['run_attempt']) > 0 and str(provider['artifact_id']).isdigit()
            and re.fullmatch(r'[0-9a-f]{64}', provider['artifact_sha256']),
            'Missing provider run/workflow/archive digest binding')
    files = evidence['evidence_files']
    require(isinstance(files, dict) and files, 'Missing hash-bound raw verification evidence')
    for name, digest in files.items():
        require(name.startswith(EVIDENCE_DIR) and name != ACCEPTANCE
                and re.fullmatch(r'[0-9a-f]{64}', digest), 'Invalid final evidence member')
        require(sha(safe_path(repo, name)) == digest, 'Accepted evidence member changed: ' + name)
    check_review_fingerprint(repo)
    safe_path(repo, REPORT)
    require(sha(path) == summary_sha, 'Acceptance summary changed during gate validation')
    return evidence


def replace_once(text, old, new):
    require(text.count(old) == 1, 'Expected exactly one documentation anchor: ' + old[:100])
    return text.replace(old, new, 1)


def replace_pattern(text, pattern, replacement):
    result, count = re.subn(pattern, replacement, text)
    require(count == 1, 'Expected exactly one current-count anchor: ' + pattern)
    return result


def replace_paragraph(text, prefix, replacement):
    pieces = text.split('\n\n')
    matches = [i for i, piece in enumerate(pieces) if piece.startswith(prefix)]
    require(len(matches) == 1, 'Own coordination/plan paragraph changed: ' + prefix)
    pieces[matches[0]] = replacement
    return '\n\n'.join(pieces)


def source_checks(repo, names, material):
    checks = []
    for name in names:
        source = safe_path(repo, name).read_text()
        for declaration in DECLARATIONS[Path(name).stem]:
            if declaration.startswith('run_cmd '):
                match = re.search(r'^run_cmd\b', source, re.M)
            else:
                short = declaration.rsplit('.', 1)[-1]
                match = re.search(r'^(?:theorem|def|structure|abbrev)\s+' + re.escape(short) + r'\b', source, re.M)
            require(match is not None, 'Source check declaration not found: ' + declaration)
            checks.append({'path': name, 'declaration': declaration,
                           'line': source.count('\n', 0, match.start()) + 1,
                           'sourceSha256': OWNED_HASHES[name], 'materialHypotheses': material})
    return checks


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def prepare_changes(repo, evidence, summary_sha, base, proof_head, protected):
    milestones = load_json(repo / METADATA[0])
    catalogue = load_json(repo / METADATA[1])
    audit = load_json(repo / METADATA[2])
    before_m, before_c, before_a = copy.deepcopy((milestones, catalogue, audit))
    nodes = {n['id']: n for n in milestones['nodes']}
    old_nodes = {n['id']: n for n in before_m['nodes']}
    catalogue_nodes = {n['id']: n for n in catalogue['nodes']}
    require(len(nodes) == len(milestones['nodes']) and len(catalogue_nodes) == len(catalogue['nodes']),
            'Duplicate node identifiers')
    require(KEY not in milestones['meta'] and KEY not in catalogue['sourceEvidence'] and KEY not in audit,
            'This contribution is already integrated or has an unreviewed prior integration')
    for key in UPDATED:
        require(node_digest(nodes[key]) == REVIEWED_NODE_HASHES[key]
                and nodes[key] == catalogue_nodes[key]
                and audit['activeContracts'][key]['nodeSha256'] == REVIEWED_NODE_HASHES[key],
                'An eligible reviewed node/copy has changed: ' + key)
    require(all(nodes[key]['status'] == 'open' for key in PROMOTED)
            and nodes[WEIGHT]['status'] == 'proved', 'Unexpected eligible-action statuses')
    before_counts = dict(Counter(n['status'] for n in nodes.values()))
    for key in PROMOTED:
        nodes[key]['status'] = 'proved'
        nodes[key]['evidence'] = ENERGY_EVIDENCE if key == 'energy-equality' else CLASS_EVIDENCE
        nodes[key]['files'] += [p for p in OWNED_HASHES if p not in nodes[key]['files']]
    nodes[WEIGHT]['evidence'] += WEIGHT_EVIDENCE
    nodes[WEIGHT]['files'] += [p for p in WEIGHT_SOURCES if p not in nodes[WEIGHT]['files']]
    for key in UPDATED:
        allowed = {'evidence', 'files'} | ({'status'} if key in PROMOTED else set())
        require({k: v for k, v in nodes[key].items() if k not in allowed} ==
                {k: v for k, v in old_nodes[key].items() if k not in allowed},
                'A mathematical contract or selected witness changed: ' + key)
        catalogue_nodes[key].clear()
        catalogue_nodes[key].update(copy.deepcopy(nodes[key]))
        review = audit['activeContracts'][key]
        review['nodeSha256'] = node_digest(nodes[key])
        review['reviewBasis'] += [KEY]
        review['sourceChecks'] += source_checks(repo, WEIGHT_SOURCES if key == WEIGHT else OWNED_HASHES,
                                               'Supporting initial-choice strengthening only. ' + MATERIAL if key == WEIGHT else MATERIAL)
    for path, digest in OWNED_HASHES.items():
        require(path not in audit['sourceSha256'] or audit['sourceSha256'][path] == digest,
                'An existing source-audit fingerprint conflicts: ' + path)
        audit['sourceSha256'][path] = digest
    for path in (ACCEPTANCE, REPORT, REVIEW):
        relative = str(Path(path).relative_to('blueprint'))
        digest = sha(safe_path(repo, path))
        require(relative not in audit['reviewFiles'] or audit['reviewFiles'][relative] == digest,
                'An existing review fingerprint conflicts: ' + path)
        audit['reviewFiles'][relative] = digest
    counts = dict(Counter(n['status'] for n in nodes.values()))
    n_nodes, n_edges = len(nodes), sum(len(n['needs']) for n in nodes.values())
    candidate = evidence['candidate_verification']
    record = {
        'integrationBase': base, 'proofHead': proof_head,
        'evidence': 'evidence/native-base-limiting-conservation/acceptance.json',
        'evidenceSha256': summary_sha, 'report': 'evidence/native-base-limiting-conservation.md',
        'sourceReview': 'evidence/native-base-limiting-conservation-review.md',
        'implementationDigest': IMPLEMENTATION_DIGEST, 'actions': list(UPDATED),
        'statusChanges': {key: 'open -> proved' for key in PROMOTED},
        'supportingEvidenceOnly': [WEIGHT], 'addedActions': [], 'retiredActions': [],
        'arrowsAdded': 0, 'arrowsRemoved': 0, 'statusCountsBefore': before_counts,
        'statusCountsAfter': counts, 'activeActions': n_nodes, 'activeArrows': n_edges,
        'strictSources': 11, 'freshAffectedSourceReplays': 14, 'freshUnion': 21,
        'verifiedClosure': 11608, 'audit': candidate['audit_summary'],
        'hostedRun': {key: candidate[key] for key in ('run_id', 'run_attempt', 'workflow_commit', 'source_dag_sha256')},
        'scope': SCOPE, 'wholeProjectFreshReplay': False,
        'statementsAssumptionsWitnessesTitlesInputsAndGeometryUnchanged': True,
    }
    milestones['meta'][KEY] = copy.deepcopy(record)
    catalogue['sourceEvidence'][KEY] = {
        'current': True, 'evidence': record['evidence'], 'scope': SCOPE,
        'records': [{'path': p, 'sourceSha256': h,
                     'activeSupport': list(UPDATED if p in WEIGHT_SOURCES else PROMOTED)}
                    for p, h in OWNED_HASHES.items()],
    }
    audit[KEY] = {**copy.deepcopy(record),
                  'previousRecords': {key: old_nodes[key] for key in UPDATED},
                  'preservedFilesSha256': protected,
                  'otherActiveNodeObjectsSha256': digest_json({k: v for k, v in old_nodes.items() if k not in UPDATED})}
    audit['activeNodeCount'], audit['activeEdgeCount'], audit['statusCounts'] = n_nodes, n_edges, counts
    # Preserve every unowned node and review object, including inactive catalogue rows.
    require([n['id'] for n in milestones['nodes']] == [n['id'] for n in before_m['nodes']], 'Node order changed')
    for old in before_m['nodes']:
        if old['id'] not in UPDATED:
            require(nodes[old['id']] == old and audit['activeContracts'][old['id']] == before_a['activeContracts'][old['id']],
                    'An unowned node/review changed: ' + old['id'])
    for old in before_c['nodes']:
        if old['id'] not in UPDATED:
            require(catalogue_nodes[old['id']] == old, 'An unowned catalogue object changed: ' + old['id'])
    require({k: v for k, v in milestones['meta'].items() if k != KEY} == before_m['meta'], 'An unowned metadata field changed')
    require({k: v for k, v in catalogue['sourceEvidence'].items() if k != KEY} == before_c['sourceEvidence'],
            'An existing source-evidence record changed')
    for key in PROMOTED:
        require(all(nodes[dep]['status'] == 'proved' for dep in nodes[key]['needs']),
                'Promotion still has an unfinished prerequisite: ' + key)
    require(set(audit['activeContracts']) == set(nodes), 'Source audit does not cover current nodes')
    for key, node in nodes.items():
        require(audit['activeContracts'][key]['nodeSha256'] == node_digest(node), 'Pre-existing or new node-review drift: ' + key)
    for path, digest in audit['sourceSha256'].items():
        require(sha(safe_path(repo, path)) == digest, 'Source-audit fingerprint drift: ' + path)
    changes = {METADATA[0]: json_bytes(milestones), METADATA[1]: json_bytes(catalogue), METADATA[2]: json_bytes(audit)}
    declarations, private = candidate['audit_summary']['declarations'], candidate['audit_summary']['private']
    verification_text = (
        f'All **11 additive Lean sources** passed fresh hosted warning-as-error checks. '
        f'The exhaustive audit covers **{declarations} originating declarations**, including '
        f'**{private} private/generated declarations**, in **10 implementation origins**, '
        f'and checks **35 required public heads** with their source-declared kinds; recursive '
        f'axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. '
        f'All fourteen affected modules were replayed freshly; the distinct forced union '
        f'has twenty-one modules. The 11,608-module closure has authenticated exact-source, '
        f'configuration, dependency and artifact evidence. This is a scoped fresh check '
        f'with validated dependencies, not a fresh compilation of every project source.'
    )
    contribution_text = (
        'The [base limiting-conservation contribution]({report}) closes the unchanged '
        '`energy-equality` and `class-stabilization` actions. It constructs the actual '
        'base-stage index and combines the missing base energy/class proof with the '
        'existing proper-stage theorem at one initial datum and positive weight. '
        'Every required index-one/index-two sequence now constructs original ordered '
        'profiles and one conserved limit, retaining the full chords, centres, maps '
        'and common final subsequence. The selected-weight action receives supporting '
        'evidence only. Prescribed base-chart and native-stratum index attachments, '
        'exact-chart surjectivity, coherent collars, compactification and the full '
        'Jain theorem retain their separate obligations.'
    )
    for name, link_prefix in (('README.md', 'blueprint/'), ('blueprint/README.md', '')):
        text = (repo / name).read_text()
        insertion = contribution_text.format(report=link_prefix + 'evidence/native-base-limiting-conservation.md')
        insertion += '\n\n' + verification_text + ' [Accepted evidence](' + link_prefix + 'evidence/native-base-limiting-conservation/acceptance.json).'
        text = replace_once(text, 'The concurrent Claude BaseCorrection/Recovery contribution',
                            insertion + '\n\nThe concurrent Claude BaseCorrection/Recovery contribution')
        text = replace_once(text, 'Base limiting conservation, stable collar coverage and compactification remain open.',
                            'Base limiting conservation is now formalized at the required fixed-index scope; stable collar coverage and compactification remain open.')
        text = replace_once(text, 'the broader all-stage actions remain Open for base P(∅) accounting.',
                            'the later base limiting-conservation contribution now supplies the missing P(∅) accounting and closes the two all-stage conservation actions.')
        if name == 'README.md':
            text = replace_pattern(text, r'The displayed blueprint contains \*\*[\d,]+ atomic actions and [\d,]+ arrows\*\*, the full prerequisite closure of target: \*\*[\d,]+ Formalized, [\d,]+ Open and [\d,]+ Conditional\*\*\.',
                f'The displayed blueprint contains **{n_nodes} atomic actions and {n_edges} arrows**, the full prerequisite closure of target: **{counts["proved"]} Formalized, {counts["open"]} Open and {counts["conditional"]} Conditional**.')
        else:
            text = replace_pattern(text, r'The current graph contains [\d,]+ actions and [\d,]+ arrows: [\d,]+ Formalized, [\d,]+ Open and [\d,]+ Conditional\.',
                f'The current graph contains {n_nodes} actions and {n_edges} arrows: {counts["proved"]} Formalized, {counts["open"]} Open and {counts["conditional"]} Conditional.')
        changes[name] = text.encode()
    text = (repo / 'leftover_plan.md').read_text()
    text = replace_pattern(text, r'The \[current blueprint\]\(blueprint/index.html\) has \*\*[\d,]+ actions and [\d,]+ arrows: [\d,]+ Formalized, [\d,]+ Open and [\d,]+ Conditional\*\*\.',
        f'The [current blueprint](blueprint/index.html) has **{n_nodes} actions and {n_edges:,} arrows: {counts["proved"]} Formalized, {counts["open"]} Open and {counts["conditional"]} Conditional**.')
    text = replace_paragraph(text, 'The broader energy and class actions remain Open because',
        'The [base limiting-conservation contribution](blueprint/evidence/native-base-limiting-conservation.md) now supplies the original P(∅) energy and integral-class accounting and constructs the all-stage extraction at the retained actual index. The unchanged `energy-equality` and `class-stabilization` actions are Formalized after independent acceptance of all eleven fresh strict roots, all fourteen affected replays and the exhaustive audit. The same datum, original positive weight, full chords, profiles, centres and common final restriction are retained. The [previous plan](blueprint/evidence/native-paper-frontier/previous-leftover-plan.md) remains a historical checkpoint.')
    text = replace_once(text, '## 1. Finish the original base limiting configurations',
                        '## 1. Attach the retained base index to native strata')
    text = replace_paragraph(text, 'Complete the base-stage limiting energy and integral-class identities',
        'The original low-dimensional base energy and integral-class conservation proofs are complete at the stated retained-index scope. `allStage_lowDim_conservation` constructs the original profiles and a single conserved limit for every stage; `allStage_lowDim_selected_conservation` consumes any supplied selection of that same actual type. The retained base integer is realized by an actual full original graph-section derivative. The remaining prescribed-chart, native-quotient and compactification interfaces must still consume their own exact verified producers: conservation does not identify this indexed chart with an independently selected onto chart, prove an index-one/isolation bridge, or identify every native topological one-dimensional stratum with retained index two. Preserve the same original datum, weight, full chords, retained frames and offsets in the later constructions, and retain the future coherent family without identifying it with the older pointwise choices.')
    text = replace_once(text, 'Use `ordinaryStage_lowDim_selected_conservation` when both energy and class are needed: it supplies them on one common restriction of the existing profiles and centres, including the original all-chart-jet convergence.',
        'Use `allStage_lowDim_selected_conservation` when both energy and class are needed on supplied original profiles: it supplies them on one common restriction of those profiles and centres, including the original all-chart-jet convergence. `allStage_lowDim_conservation` also constructs the required profiles and one preceding energy bound at every stage.')
    text = replace_once(text, 'Use those collars and the required base accounting to construct',
                        'Use those collars and the now-proved all-stage energy/class accounting to construct')
    text = replace_paragraph(text, 'Every new source in the current contribution has a successful warning-as-error receipt',
        'Earlier contributions retain their own recorded verification scopes. For conservation, all eleven owned roots and all fourteen affected modules have fresh hosted checks, with exact source/configuration/direct-import snapshots, compiler/log hashes and all six output hashes. The exhaustive audit covers every actual-origin declaration, including private/generated declarations, and the 35 required public names with source-declared kinds. The authenticated 11,608-module closure and final independent acceptance are recorded in [acceptance.json](blueprint/evidence/native-base-limiting-conservation/acceptance.json). This is scoped verification with validated dependencies, not a fresh whole-project compilation. Native strata, coherent collars and geometric boundary constructions retain their separate hypotheses and ownership.')
    changes['leftover_plan.md'] = text.encode()
    text = (repo / 'blueprint/coordination.md').read_text()
    run_url = 'https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/' + str(candidate['run_id'])
    completed = (
        'Completed base limiting-conservation verification (`33b22`): the exact eleven additive '
        'sources in [PR #12](https://github.com/gexahedron/unit-vector-flows-lean/pull/12) retain '
        f'the ten-implementation fingerprint `{IMPLEMENTATION_DIGEST}`. The independently '
        f'accepted [hosted run]({run_url}), attempt {candidate["run_attempt"]}, freshly checked '
        'all eleven strict roots and all fourteen affected modules (twenty-one distinct forced '
        f'modules), validated the 11,608-module closure, and completed the ten-origin/'
        f'{declarations}-declaration/{private}-private/35-required-public-head exhaustive audit '
        'with only the standard three recursive axioms. Exact source, configuration, compiler, '
        'dependency and all-six-output evidence is authenticated in '
        '[acceptance.json](evidence/native-base-limiting-conservation/acceptance.json). '
        'The earlier partial local checkpoints and failed first hosted run remain historical '
        'provenance and supply no final current-input credit. Exactly `energy-equality` and '
        '`class-stabilization` become Formalized; selected-weight evidence is supporting only. '
        'No shared-host compiler queue or further source claim is opened. Arbitrary-sequence '
        'conservation does not equate old/new frame choices or impose the pointwise family’s '
        '`proper` field on a future coherent collar family.'
    )
    text = replace_paragraph(text, 'Current base limiting-conservation verification (`33b22`, 6 Dec):', completed)
    text = replace_paragraph(text, 'Active Codex base limiting-conservation lane (5 Dec, session `33b22`,',
        'Completed Codex base limiting-conservation lane (`33b22`, branch `codex/base-limiting-conservation-20261205-33b22`): the ten implementations and exhaustive audit under `NativeBaseStageLimiting*` / `NativeAllStageLowDimConservation*` supply the original base-stage limiting energy and integral-class conservation and their all-stage bridge. Final authenticated hosted strict/audit evidence and independent mathematical/same-witness review support exactly the unchanged `energy-equality` and `class-stabilization` actions. The selected-weight action receives evidence only. Same original datum, positive weight, full chords, actual profiles and one final subsequence are retained. Prescribed base-chart/native-stratum attachment, exact-chart surjectivity, coherent collars, compactification, boundary weights and the final theorem remain separate. Existing contributor sources, all other claims, the manuscript, every action contract/input and frozen geometry are preserved. No additional lane is claimed.')
    text = replace_paragraph(text, 'Build-sharing recovery notice (`33b22`, 6 Dec):',
        'Build-sharing recovery record (`33b22`, 6 Dec): the earlier local scratch compiler outputs and receipts remain unavailable after the interruption. Their historical paths and partial checkpoints provide no final current-input credit. Final acceptance instead rests on the fresh isolated hosted run and its independently authenticated complete evidence, including the provider archive digest and exact source/configuration/dependency inventories. No compiler outputs are adopted by this metadata integration and no shared-host compiler queue is opened. The exact proof sources remain published in PR #12; the two claimed conservation actions are Formalized only after complete fresh acceptance. All other contributor lanes and their evidence scopes remain unchanged.')
    changes['blueprint/coordination.md'] = text.encode()
    return changes, record


def atomic_write(path, data):
    mode = path.stat().st_mode & 0o777
    fd, temporary = tempfile.mkstemp(prefix='.conservation-', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.chmod(temporary, mode)
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=DEFAULT_REPO)
    parser.add_argument('--evidence-summary', type=Path, required=True)
    parser.add_argument('--summary-sha256', required=True,
                        help='Final acceptance-summary hash pinned by root/independent review')
    parser.add_argument('--integration-base', required=True,
                        help='Full reviewed upstream-main SHA, which must be an ancestor of proof HEAD')
    parser.add_argument('--apply', action='store_true',
                        help='Write only the gated metadata, then build actual blueprint/index.html without relayout')
    args = parser.parse_args()
    repo = args.repo.resolve()
    proof_head = clean_baseline(repo, args.integration_base)
    evidence = acceptance_gate(repo, args.evidence_summary, args.summary_sha256, args.integration_base, proof_head)
    tracked = tracked_files(repo)
    preserved = {name: sha(safe_path(repo, name)) for name in tracked if name not in MUTABLE}
    protected_names = set(PROTECTED) | {p for p in tracked if p.startswith('paper/')} | set(CONFIG_HASHES)
    protected = {name: preserved[name] for name in sorted(protected_names)}
    before = {name: safe_path(repo, name).read_bytes() for name in MUTABLE}
    changes, record = prepare_changes(repo, evidence, args.summary_sha256, args.integration_base, proof_head, protected)
    require(set(changes) == set(METADATA), 'Unexpected metadata write set')
    plan = {'schema': 'gexahedron.base-conservation-metadata-integration/v1',
            'applied': False, 'integration_base_sha': args.integration_base, 'proof_head': proof_head,
            'acceptance_summary_sha256': args.summary_sha256,
            'status_changes': record['statusChanges'], 'supporting_evidence_only': [WEIGHT],
            'counts_before': record['statusCountsBefore'], 'counts_after': record['statusCountsAfter'],
            'active_actions': record['activeActions'], 'active_arrows': record['activeArrows'],
            'preserved_tracked_files': len(preserved), 'preserved_tracked_sha256': digest_json(preserved),
            'protected_sha256': protected,
            'planned_metadata_sha256': {name: digest_bytes(data) for name, data in changes.items()},
            'build_command': [sys.executable, 'blueprint/build.py'], 'relayout': False}
    if not args.apply:
        print(json.dumps(plan, indent=2, sort_keys=True))
        return
    # Revalidate the baseline and evidence immediately before the first write.
    clean_baseline(repo, args.integration_base, proof_head)
    acceptance_gate(repo, args.evidence_summary, args.summary_sha256, args.integration_base, proof_head)
    require(all(sha(safe_path(repo, p)) == h for p, h in preserved.items()),
            'A protected/current contributor file changed during planning')
    require(all(safe_path(repo, p).read_bytes() == data for p, data in before.items()),
            'Shared metadata changed during planning')
    written = {}
    try:
        for name, data in changes.items():
            atomic_write(repo / name, data)
            written[name] = digest_bytes(data)
        result = subprocess.run([sys.executable, 'blueprint/build.py'], cwd=repo,
                                env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1'},
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for name in GENERATED:
            written[name] = sha(safe_path(repo, name))
        require(result.returncode == 0, 'Frozen blueprint build failed:\n' + result.stdout)
        require(git(repo, 'rev-parse', 'HEAD').decode().strip() == proof_head,
                'HEAD changed during integration')
        require(all(sha(safe_path(repo, p)) == h for p, h in preserved.items()),
                'A protected source/paper/layout/other-contributor file changed')
        require(all(sha(safe_path(repo, p)) == digest_bytes(data) for p, data in changes.items()),
                'Builder or concurrent writer altered the planned metadata')
        require(sha(safe_path(repo, ACCEPTANCE)) == args.summary_sha256
                and all(sha(safe_path(repo, p)) == h for p, h in evidence['evidence_files'].items()),
                'Accepted evidence changed during integration')
        git(repo, 'diff', '--check')
        plan['applied'] = True
        plan['build_output'] = result.stdout.strip()
        plan['final_files_sha256'] = {name: sha(safe_path(repo, name)) for name in MUTABLE}
        print(json.dumps(plan, indent=2, sort_keys=True))
    except BaseException:
        # Restore only files still bearing the bytes this helper/builder wrote.
        # A concurrent modification is left intact and reported, never overwritten.
        not_restored = []
        for name, digest in written.items():
            path = repo / name
            if path.is_file() and not path.is_symlink() and sha(path) == digest:
                atomic_write(path, before[name])
            else:
                not_restored.append(name)
        if not_restored:
            print('Concurrent changes were left intact; manual review required: ' + ', '.join(not_restored), file=sys.stderr)
        raise


if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print('Conservation integration refused: ' + str(error), file=sys.stderr)
        sys.exit(1)
