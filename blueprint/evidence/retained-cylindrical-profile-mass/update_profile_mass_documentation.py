#!/usr/bin/env python3
"""Prepare or apply nine narrow documentation edits after genuine proof acceptance.

--preview writes an explicitly unaccepted proposal outside the repository. It
projects only this lane's three status changes and one edge in memory.
--apply requires the real independent PASS, completed integration, matching live
sources/configuration/evidence and live blueprint counts. It changes no proof,
mathematical status, graph, or other contributor's coordination paragraph. It
also copies the exact frozen independent reviews and notation-repair history.
"""
from __future__ import annotations

import argparse
import collections
import copy
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

MASS = 'cross-block-bubbles--profile-bubble-mass'
RESIDUAL = 'cross-block-bubbles--residual-chain-index'
EXCLUDE = 'cross-block-bubbles'
FINITE = 'cylindrical-test-curves--member-chords-finite'
ENERGY = 'cross-block-bubbles--relative-chain-energy-index'
RIGID = 'cross-block-equation--rigid-finiteness'
WEIGHTS = 'cross-block-equation--broken-end-weights'
PROMOTED = (MASS, RESIDUAL, EXCLUDE)
PREFIX = 'JainFirst.Pairwise.NativeCylindricalProfileMass'
OWN = {PREFIX + suffix for suffix in ('', 'Weights', 'Audit', 'Unconditional', 'Selected', 'SelectedAudit')}
DOCS = ('README.md', 'blueprint/README.md', 'leftover_plan.md', 'blueprint/coordination.md')
EVIDENCE = 'blueprint/evidence/retained-cylindrical-profile-mass'
INTEGRATION_SHA256 = '8488a5fa2d073551ba1e45fc852a8df8aa409f6f6058d48610eab403d5e2960d'
POST_INTEGRATION_REVIEWS = (
    ('profile-mass-integration-review.md', 'profile-mass-integration-review.md',
     '7c0ab6494ec5bbcbe7149a4904c00d2c12f19969bcbfb83a802d156050e55038'),
    ('hosted/acceptor-source-review.json', 'acceptor-source-review.json',
     '0bd8bceb68a79f958861f4d96f0918b426f0b81880462c69ac6fbf04daf0d3f8'),
    ('edge-repair/independent-referee.json', 'edge-repair-independent-referee.json',
     '89f52696db39fd98c668d8841f957639660a10e5f03fca5c14990c410446354f'),
    ('profile-mass-notation-repair-referee-20261206.md', 'notation-repair-referee-20261206.md',
     'bb13ca0dbdd4ea694cea9e8611c4f23fc06cd2afd9e5e79c07291e63aaa93058'),
    ('profile-mass-notation-repair-referee-20261206.json', 'notation-repair-referee-20261206.json',
     '420d3adfddc65c937e20e4ac0179dac374bf32c5a3076dbe92722521b1a1385c'),
    ('profile-mass-referee-all-sources-before-notation-repair-95de8263.json',
     'source-map-before-notation-repair-95de8263.json',
     'f0a9b7e29dbaeef3a2c1d67f3d83ce4896589f07f533c7389c7aab68f7c87ec0'),
    ('profile-mass-notation-repair.patch', 'repair.patch',
     '882faad971b52258ab7ee958241551b83b6a78077830bacf2db8b716dbea18ce'),
    ('profile-mass-projection-repair-referee-20261206.md', 'projection-repair-referee-20261206.md',
     '550a8570e747afb75b8d48999b37462d0e0b86a602f5141d5325aba2c881a5f0'),
    ('profile-mass-projection-repair-referee-20261206.json', 'projection-repair-referee-20261206.json',
     '3f56a4f1335cfa01a73c884c14ff55a527917db3fd2302945be11da1bb216c2c'),
    ('profile-mass-referee-all-sources-before-projection-repair-5178365d.json',
     'source-map-before-projection-repair-5178365d.json',
     '5ff04d5718cb153812c9f4e64c9e718c087db23551fb12f25a1a12059b46e017'),
    ('profile-mass-projection-repair.patch', 'projection-repair.patch',
     '5f166d55083cf2701db84daed7b14be2d418499a11d3bf7973f478a17e92b6b7'),
)
EXPECTED_SOURCES = {
    'JainFirst/Pairwise/NativeCylindricalProfileMass.lean': 'd49a1d9da0478685088fe566a6c19d0faf2a18dfdaa234369ee1330d3695c530',
    'JainFirst/Pairwise/NativeCylindricalProfileMassWeights.lean': 'ec573614ef71cde716ddf856c57a1b18f8f767941e40bf7dfd71b838fe209297',
    'JainFirst/Pairwise/NativeCylindricalProfileMassAudit.lean': 'a59bd4aad4392a39a102242a95bc0fbd4fcd14490495dcbaf78cdb8c15ad0c3e',
    'JainFirst/Pairwise/NativeCylindricalProfileMassUnconditional.lean': '1789922da0932879c50f8c19a871bc6b47839e969666648e93f51a55e542b130',
    'JainFirst/Pairwise/NativeCylindricalProfileMassSelected.lean': 'c4647448f1e35945e043bd3e72c7ee6707b2425fdddca7f0f176862f82a060b9',
    'JainFirst/Pairwise/NativeCylindricalProfileMassSelectedAudit.lean': 'f8158ef3cd622b89333f0f3fca985030a6539ea2f8c4f1b8444298ea6880a681',
}
PARAGRAPHS = {
    'readme_cross': ('README.md', 'The cross-block no-bubble route now retains', '2eeaadf8c38769f2f2a8c0bce028840e04434d028dc376bd50e577a069b69f06'),
    'blueprint_cross': ('blueprint/README.md', 'The cross-block exclusion uses one retained matched chain.', '6249a39fcaaaa35a009b60e1471c0959a6bd76cae0d19b8f805cd6bc70b41153'),
    'leftover_mass': ('leftover_plan.md', 'Attach the existing chain-index and relative-area deductions', '79c064a4f102a738fc475c269ec6a019bbd37189a04bd03d960ab29dbfcabbc7'),
    'leftover_rigid': ('leftover_plan.md', 'The [original cylindrical rigid-finiteness deduction]', '4dfa7d2ec818c7fdac9c9f2e1376d0648ee0e81d1eb76bbd4f0d0d4e441cd03c'),
    'coordination_claim': ('blueprint/coordination.md', 'Active Codex retained cylindrical profile/bubble mass lane', '22e5d2419830dd5a37fcb629bfd658448849aef9383d382b296f9cc8f71646b7'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read_json(path):
    return json.loads(Path(path).read_bytes())


def relative_file(repo, name):
    path = repo / name
    require(not Path(name).is_absolute() and '..' not in Path(name).parts and
            path.resolve().is_relative_to(repo) and path.is_file(), 'Invalid repository file: ' + name)
    return path


def counts_of(data):
    nodes = data['nodes']
    require(len({n['id'] for n in nodes}) == len(nodes), 'Duplicate live action')
    counts = collections.Counter(n['status'] for n in nodes)
    require(set(counts) <= {'proved', 'open', 'conditional'}, 'Unexpected live action status')
    return {'actions': len(nodes), 'arrows': sum(len(n['needs']) for n in nodes),
            **{s: counts[s] for s in ('proved', 'open', 'conditional')}}


def accepted_state(repo, accepted_path):
    raw = accepted_path.read_bytes()
    accepted = json.loads(raw)
    require(accepted['schema'] == 'jain-first.profile-mass-hosted-independent-acceptance.v1' and
            accepted['status'] == 'PASS', 'A genuine independent PASS is required')
    require(accepted['sourceHashes'] == EXPECTED_SOURCES, 'Reviewed six-source proof changed')
    for collection in ('sourceHashes', 'projectSourceSha256', 'rootConfigSha256'):
        require(accepted[collection], 'Missing accepted source/configuration inventory')
        for name, sha in accepted[collection].items():
            require(digest(relative_file(repo, name).read_bytes()) == sha,
                    'Accepted source/configuration changed: ' + name)
    checks = accepted['strictChecks']
    require(len(checks) == 6 and {x['module'] for x in checks} == OWN and
            all(x['exitCode'] == 0 and x['warningAsError'] is True and x['sameRun'] is True for x in checks),
            'Six fresh strict owned checks are required')
    saved = relative_file(repo, EVIDENCE + '/independent-hosted-acceptance.json')
    require(saved.read_bytes() == raw, 'Independent PASS is not the integrated acceptance record')
    require(digest(relative_file(repo, EVIDENCE + '/accept_profile_mass_hosted.py').read_bytes()) ==
            accepted['acceptorSha256'], 'Integrated acceptor differs from accepted program')
    receipt = read_json(relative_file(repo, EVIDENCE + '.json'))
    require(receipt['schema'] == 'jain-first.retained-cylindrical-profile-mass.v2' and
            receipt['status'] == 'PASS' and receipt['actions'] == {n: 'proved' for n in PROMOTED},
            'Completed exact three-action integration is required')
    for field in ('sourceHashes', 'strictChecks', 'audit', 'proofSourceCommit', 'runId',
                  'artifactId', 'artifactSha256', 'validationCounts', 'validationScope'):
        require(receipt[field] == accepted[field], 'Integration differs from accepted evidence: ' + field)
    paper = receipt['paper']
    require(paper['status'] == 'PASS' and
            digest(relative_file(repo, paper['source']).read_bytes()) == paper['sourceSha256'] and
            digest(relative_file(repo, paper['pdf']).read_bytes()) == paper['pdfSha256'],
            'Accepted manuscript source/PDF changed')
    data = read_json(repo / 'blueprint/milestones.json')
    live = {n['id']: n for n in data['nodes']}
    require(all(live[n]['status'] == 'proved' for n in (*PROMOTED, FINITE, ENERGY, RIGID)),
            'Required mathematical integration is not complete')
    require(live[WEIGHTS]['status'] == 'open', 'Weight status changed; review its documentation separately')
    require(FINITE in live[MASS]['needs'], 'Required finite-chord prerequisite is missing')
    counts = counts_of(data)
    source_audit = read_json(repo / 'blueprint/evidence/complete-source-audit.json')
    require(source_audit['activeNodeCount'] == counts['actions'] and
            source_audit['activeEdgeCount'] == counts['arrows'] and
            set(source_audit['statusCounts']) <= {'proved', 'open', 'conditional'} and
            {s: source_audit['statusCounts'].get(s, 0) for s in ('proved', 'open', 'conditional')} ==
            {s: counts[s] for s in ('proved', 'open', 'conditional')},
            'Live source-audit counts disagree')
    lock = read_json(repo / 'blueprint/frozen.lock.json')
    require(lock['nodes'] == counts['actions'] and lock['edges'] == counts['arrows'],
            'Frozen structure was not integrated')
    return data, counts, accepted


def proposal_state(repo):
    data = copy.deepcopy(read_json(repo / 'blueprint/milestones.json'))
    before = counts_of(data)
    live = {n['id']: n for n in data['nodes']}
    for key in PROMOTED:
        require(live[key]['status'] in {'open', 'conditional', 'proved'}, 'Unexpected proposed action status')
        live[key]['status'] = 'proved'
        live[key].pop('conditionalOn', None)
    if FINITE not in live[MASS]['needs']:
        live[MASS]['needs'].append(FINITE)
    return before, counts_of(data)


def prose(accepted):
    run = ('the successful source-bound hosted run' if accepted is None else
           '[hosted run ' + str(accepted['runId']) + '](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/' + str(accepted['runId']) + ')')
    return {
        'readme_cross': (
            'The [retained cylindrical profile-mass contribution](blueprint/evidence/retained-cylindrical-profile-mass.json) '
            'formalizes three original actions: the retained profile/bubble mass bound, the nonpositive index of that same '
            'retained chain, and fixed-member cross-block concentration exclusion. For original full-index-two fixed-ended '
            'sequences on every retained outgoing member and every required incoming member (`edge ∉ s`, including the '
            'empty stage), concentration supplies one strict '
            'original subsequence and an actual finite matched profile chain with its full exterior/intermediate chords, '
            'compact-window convergence and original-density mass readback; its total energy plus 2π is at most the source '
            'energy. Claude’s proved same-member energy–index identity gives a nonpositive total index for that very chain, '
            'while original selected regularity and distinct cross-block ends give a positive total. The final theorem calls '
            'the original packet/member selector once, retains β, rate, δ, F, aL, p*, S and b*, and has no separate hEI, hMass '
            'or hReg premise. Six owned modules have fresh strict checks and two exhaustive actual-origin audits; the evidence '
            'distinguishes inherited dependencies from those new checks. Supporting original exponent/weight consumers remove '
            'the independent mass premise, while full index-two boundary classification, compactification, collars, the weighted '
            'boundary identity and continuation bubbling remain separate obligations. The full Jain theorem remains Open.'),
        'blueprint_cross': (
            'The [retained cylindrical profile-mass construction](evidence/retained-cylindrical-profile-mass.json) now '
            'formalizes `cross-block-bubbles--profile-bubble-mass`, `cross-block-bubbles--residual-chain-index` and '
            '`cross-block-bubbles`. Concentration in an original full-index-two fixed-ended sequence on a retained '
            'outgoing or required incoming member supplies one strict original subsequence and one finite matched '
            'profile chain with the original full chords, physical convergence, '
            'compact-mass readback and original-energy +2π bound. Claude’s retained-member energy–index theorem and the '
            'selected regularity/translation argument give opposite total-index bounds on that same chain. One call of '
            'the original selector retains all original parameters and selections, with no standalone hEI/hMass/hReg '
            'premise. The finite full-chord prerequisite is explicit. Supporting original coefficient consumers retain '
            'their actual profile/order/complement-mass inputs; the full broken-end weight action stays Open. Full '
            'compactification, collars, the weighted boundary identity and continuation bubbling remain separate. '
            'Six now-unused proved trine translation features remain available only in the preserved catalogue/history. '
            'The exact R53 source and real-coordinate implications keep their accepted scopes.'),
        'leftover_mass': (
            'The [retained cylindrical profile-mass contribution](blueprint/evidence/retained-cylindrical-profile-mass.json) '
            'now closes the actual +2π profile/bubble mass budget for concentrating full-index-two fixed-ended sequences, '
            'the nonpositive total index of the same retained chain, and fixed-member cross-block concentration exclusion. '
            'Claude’s proved energy–index identity is applied to '
            'that same actual chain and source; original selected regularity supplies its positive-index contradiction. '
            'The complete original selector is called once, preserving β, rate, δ, F, aL, p*, S and b*, with no separate '
            'hEI/hMass/hReg assumption. Both required profiles retain their original full chords, subsequence, convergence '
            'and compact-mass readback. Reuse these constructions at the original selected member and weight. The new '
            'original exponent/weight corollaries derive the mass input, while actual profile convergence, order and '
            'small complementary mass remain explicit in those coefficient consumers.'),
        'coordination_claim': (
            'Completed Codex retained cylindrical profile/bubble mass lane (6 Dec, session `606cb5`, branch '
            '`codex/cylindrical-profile-mass-20261206-606cb5`; claim RELEASED): '
            '`cross-block-bubbles--profile-bubble-mass`, `cross-block-bubbles--residual-chain-index` and '
            '`cross-block-bubbles` are Formalized by six additive `JainFirst/Pairwise/NativeCylindricalProfileMass*` '
            'modules. For any concentrating original full-index-two fixed-ended sequence on a literal retained outgoing '
            'or required incoming member (`edge ∉ s`, including the empty stage), the theorem retains one strict original '
            'subsequence and one actual matched profile chain, its full chords, '
            'convergence/readback and +2π budget. Claude’s unchanged retained-member energy–index theorem gives '
            'nonpositive index for that same chain. The final original selector supplies regularity and the positive-index '
            'contradiction while retaining β, rate, δ, F, aL, p*, S and b*, with no separate hEI/hMass/hReg premise; every '
            'supplied actual full-ambient profile also has empty concentration. All six owned roots passed fresh strict '
            'checks in ' + run + ', with two exhaustive actual-origin audits of seventeen public heads (fifteen theorems '
            'and two definitions) over four implementation origins and only the standard three recursive axioms. '
            'Independent same-witness, full-contract, manuscript and source-bound artifact reviews passed. '
            '[Exact evidence](evidence/retained-cylindrical-profile-mass.json) distinguishes those fresh checks from '
            'inherited dependency evidence. The finite full-chord dependency is explicit; existing graph geometry is '
            'preserved. The manuscript’s cross-block bubbling paragraph now retains the possibly broken residual '
            'chain, and its PDF is rebuilt. The original coefficient consumers remove the independent mass premise, '
            'but `cross-block-equation--broken-end-weights` remains Open. Full compactification, collars, the weighted '
            'boundary identity and continuation bubbling remain separate. Existing end-block, native-zero, continuation '
            'and coherent-correction claims remain with their current owners.'),
    }


def plan(repo, counts, accepted):
    originals = {name: relative_file(repo, name).read_bytes() for name in DOCS}
    texts = {name: raw.decode('utf-8') for name, raw in originals.items()}
    edits = {name: [] for name in DOCS}

    def add(name, label, pattern, replacement, expected=None):
        matches = list(re.finditer(pattern, texts[name], re.MULTILINE))
        require(len(matches) == 1, 'Expected one unchanged documentation anchor: ' + label)
        match = matches[0]
        old = match.group()
        if expected:
            require(digest(old.encode()) == expected, 'Target paragraph changed; review before replacing: ' + label)
        new = replacement(old) if callable(replacement) else replacement
        edits[name].append((match.start(), match.end(), new, label, old))

    count_text = f"{counts['actions']} actions and {counts['arrows']} arrows: {counts['proved']} Formalized, {counts['open']} Open and {counts['conditional']} Conditional"
    add('README.md', 'current counts',
        r'The displayed blueprint contains \*\*\d+ atomic actions and \d+ arrows\*\*, the full prerequisite closure of target: \*\*\d+ Formalized, \d+ Open and \d+ Conditional\*\*\.',
        f"The displayed blueprint contains **{counts['actions']} atomic actions and {counts['arrows']} arrows**, the full prerequisite closure of target: **{counts['proved']} Formalized, {counts['open']} Open and {counts['conditional']} Conditional**.")
    add('blueprint/README.md', 'current counts',
        r'The current graph contains \d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\.',
        'The current graph contains ' + count_text + '.')
    add('leftover_plan.md', 'current counts',
        r'The \[current blueprint\]\(blueprint/index\.html\) has \*\*\d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\*\*\.',
        'The [current blueprint](blueprint/index.html) has **' + count_text + '**.')
    new_prose = prose(accepted)
    for key, (name, prefix, expected) in PARAGRAPHS.items():
        if key == 'leftover_rigid':
            old_claim = ('This action is Conditional only on the same-selection relative energy–index identity and '
                         'all-strip regularity. Instantiate those two inputs at the original final weight;')
            new_claim = ('Claude’s [retained-member energy–index identity](blueprint/evidence/cylindrical-chain-energy-index-referee.md) '
                         'and the original regular-member selector now discharge its former premises, and its '
                         'unconditional selected assembly is Formalized. Reuse the same selection and original final weight;')
            def replacement(old):
                require(old.count(old_claim) == 1, 'Rigid-finiteness status sentence changed')
                return old.replace(old_claim, new_claim)
        else:
            replacement = new_prose[key]
        add(name, key, '^' + re.escape(prefix) + r'.*$', replacement, expected)
    add('leftover_plan.md', 'section 5 heading',
        r'^## 5\. Finish the actual cross-block energy, mass and boundary arguments$',
        '## 5. Finish the actual cross-block boundary and weight arguments')
    outputs = {}
    records = []
    for name in DOCS:
        ordered = sorted(edits[name])
        require(all(a[1] <= b[0] for a, b in zip(ordered, ordered[1:])), 'Overlapping documentation edits')
        original = texts[name]
        cursor = 0
        pieces = []
        for start, end, new, label, old in ordered:
            pieces.extend((original[cursor:start], new))
            records.append({'path': name, 'anchor': label, 'beforeSha256': digest(old.encode()),
                            'afterSha256': digest(new.encode())})
            cursor = end
        pieces.append(original[cursor:])
        outputs[name] = ''.join(pieces).encode('utf-8')
    require(len(records) == 9, 'Scope changed from the nine reviewed documentation spans')
    return originals, outputs, records


def reviewed_copies(repo, accepted):
    require(digest(relative_file(repo, EVIDENCE + '/integrate_selected_profile_mass.py').read_bytes()) ==
            INTEGRATION_SHA256, 'Integration differs from frozen independent review')
    copies = {}
    for source, target, sha in POST_INTEGRATION_REVIEWS:
        raw = (Path(__file__).resolve().parent / source).read_bytes()
        require(digest(raw) == sha, 'Frozen independent review changed: ' + source)
        destination = repo / EVIDENCE / target
        require(not destination.exists() or destination.read_bytes() == raw,
                'Refuse to replace another independent review: ' + target)
        copies[target] = raw
    acceptor_review = json.loads(copies['acceptor-source-review.json'])
    require(acceptor_review['sha256'] == accepted['acceptorSha256'], 'Acceptor review belongs to another program')
    edge_review = json.loads(copies['edge-repair-independent-referee.json'])
    require(digest(relative_file(repo, EVIDENCE + '/repair_profile_mass_edge.py').read_bytes()) ==
            edge_review['helperSha256'], 'Edge review belongs to another helper')
    repair_review = json.loads(copies['notation-repair-referee-20261206.json'])
    before_projection = json.loads(copies['source-map-before-projection-repair-5178365d.json'])
    require(repair_review['schema'] == 'jain-first.profile-mass-notation-repair-independent-review.v1' and
            repair_review['status'] == 'SOURCE_REVIEW_PASS' and
            repair_review['sourceHashes'] == before_projection,
            'Notation-repair source review does not bind the exact pre-projection six-source proof')
    require(digest(copies['repair.patch']) == repair_review['patchSha256'] and
            digest(copies['source-map-before-notation-repair-95de8263.json']) ==
            repair_review['historicalSourceMapSha256'],
            'Notation-repair patch or historical source mapping differs from its review')
    projection_review = json.loads(copies['projection-repair-referee-20261206.json'])
    require(projection_review['schema'] == 'jain-first.profile-mass-projection-repair-independent-review.v1' and
            projection_review['status'] == 'SOURCE_REVIEW_PASS' and
            projection_review['sourceHashes'] == EXPECTED_SOURCES,
            'Projection-repair source review does not bind the exact current six-source proof')
    require(digest(copies['projection-repair.patch']) == projection_review['patchSha256'] and
            digest(copies['source-map-before-projection-repair-5178365d.json']) ==
            projection_review['historicalSourceMapSha256'],
            'Projection-repair patch or historical source mapping differs from its review')
    return copies


def write_atomic(path, raw):
    fd, temporary = tempfile.mkstemp(prefix='.profile-mass-doc-', dir=path.parent)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(raw)
        os.chmod(temporary, path.stat().st_mode & 0o777 if path.exists() else 0o644)
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


def apply_documentation(repo, accepted_path):
    repo = repo.resolve()
    _, counts, accepted = accepted_state(repo, accepted_path.resolve())
    originals, outputs, records = plan(repo, counts, accepted)
    reviews = reviewed_copies(repo, accepted)
    # Preflight all four files before changing the first one; preserve every byte
    # outside the nine reviewed spans, including other claims and old counts.
    for name, original in originals.items():
        require((repo / name).read_bytes() == original, 'Concurrent documentation edit: ' + name)
    for name in DOCS:
        write_atomic(repo / name, outputs[name])
    for name, raw in reviews.items():
        write_atomic(repo / EVIDENCE / name, raw)
    return {'status': 'DOCUMENTATION_APPLIED_AFTER_ACCEPTED_INTEGRATION', 'counts': counts,
            'acceptedSha256': digest(accepted_path.read_bytes()), 'runId': accepted['runId'],
            'files': {name: {'beforeSha256': digest(originals[name]), 'afterSha256': digest(outputs[name])}
                      for name in DOCS}, 'changedSpans': records,
            'copiedIndependentReviews': {EVIDENCE + '/' + name: digest(raw) for name, raw in reviews.items()},
            'otherClaimsAndHistoricalParagraphsPreserved': True, 'proofOrMathematicalStatusWritten': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--preview', action='store_true')
    modes.add_argument('--apply', action='store_true')
    parser.add_argument('--accepted', type=Path)
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.apply:
        require(args.accepted is not None, '--apply requires a real independent --accepted record')
        report = apply_documentation(repo, args.accepted)
    else:
        require(args.accepted is None, 'Proposal mode does not consume or fabricate acceptance')
        require(args.output_dir is not None, '--preview requires an external --output-dir')
        output = args.output_dir.resolve()
        require(not output.exists() and not output.is_relative_to(repo), 'Proposal directory must be new and outside the repository')
        before, projected = proposal_state(repo)
        originals, outputs, records = plan(repo, projected, None)
        output.mkdir(parents=True)
        patch = ['# PROPOSAL ONLY: pending genuine hosted acceptance and completed integration.\n']
        for name in DOCS:
            path = output / 'proposed-files' / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(outputs[name])
            patch.extend(difflib.unified_diff(originals[name].decode().splitlines(keepends=True),
                                             outputs[name].decode().splitlines(keepends=True),
                                             fromfile='a/' + name, tofile='b/' + name))
        (output / 'PROPOSAL_ONLY.diff').write_text(''.join(patch))
        report = {'status': 'PROPOSAL_ONLY_NOT_ACCEPTED', 'liveCounts': before, 'projectedCounts': projected,
                  'repositoryWritten': False, 'acceptanceCreated': False, 'changedSpans': records,
                  'otherClaimsAndHistoricalParagraphsPreserved': True,
                  'proposedPostIntegrationReviews': {EVIDENCE + '/' + target: sha
                                                    for _, target, sha in POST_INTEGRATION_REVIEWS},
                  'scriptSha256': digest(Path(__file__).read_bytes())}
        (output / 'proposal-review.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
