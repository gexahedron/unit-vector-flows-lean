#!/usr/bin/env python3
"""Gated, one-action metadata integration for the accepted compact-escape proof.

Default: validate all evidence/current-tree guards and print a proposed patch
summary without changing the repository. --apply performs only the listed
metadata/evidence writes, then invokes the ordinary frozen blueprint rebuild.
This program never fetches, commits, pushes, merges, or changes a Lean source.

Required independent-review JSON:
  schema: native-trine-regional-escape-independent-acceptance/v2
  status: pass; independent: true; reviewer: nonempty identifier
  proof_source_commit, verifier_sha256, artifact_review_sha256, archive_sha256,
  run_id, report_path, report_sha256
The report path is resolved relative to the JSON file when it is not absolute.
"""
import argparse
from collections import Counter
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

PROOF = '606d2ee896863f8fd3dd06431d2fc5ab3e766b1f'
VERIFIER = 'bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe'
ACTION = 'collar-coverage--trine-coherent-compact-escape'
SUPPORT_KEY = 'nativeTrineRegionalEscapeSupportingResults'
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
EVIDENCE_DIR = 'blueprint/evidence/native-trine-regional-escape'
EVIDENCE_DOC = 'blueprint/evidence/native-trine-regional-escape.md'
EVIDENCE_RECEIPT = 'blueprint/evidence/native-trine-regional-escape.json'
REVIEW_COPY = EVIDENCE_DIR + '/accepted-artifact-review.json'
INDEPENDENT_COPY = EVIDENCE_DIR + '/independent-artifact-acceptance.json'
REPORT_COPY = EVIDENCE_DIR + '/reviews/final-artifact-acceptance.md'
FILES = [
    'JainFirst/Pairwise/NativeTrineRegionalSeparation.lean',
    'JainFirst/Pairwise/NativeTrineRegionalEscape.lean',
    'JainFirst/Pairwise/NativeTrineRegionalEscapeFinite.lean',
    'JainFirst/Pairwise/NativeTrineRegionalEscapeSelected.lean',
    'JainFirst/Pairwise/NativeTrineRegionalEscapeAudit.lean',
]
EXPECTED_SOURCES = {
    FILES[0]: '8aebade35f6ccb8cacb53b87fca998e1e8ddf795166462ff58bed64452ad991d',
    FILES[1]: '8fef1a50e0c7e308f734199dc5fbcc75f64e695ae67913bc4b6f2fd81ff12955',
    FILES[2]: 'f91afa92d69f244d54973252a8444056bdb2f151ca1fd126cb272eec59e00d6f',
    FILES[3]: 'b7df0cb99b2d50ed25112da86a11e15e4d22e9409641d505ab8244be344242f9',
    FILES[4]: '43b9e2ef9a144a0b8126fe282d2b230fa19b43b2c1e693abf9d9ef2d6e0e62dc',
}
CORE_METADATA = (
    'blueprint/milestones.json', 'blueprint/evidence/complete-source-audit.json',
    'blueprint/coordination.md', 'README.md', 'blueprint/atomic/catalogue.json',
)
GENERATED = ('blueprint/index.html', 'blueprint/dependency_graph.svg',
             'blueprint/archived.html', 'blueprint/bundled.html')
FROZEN = ('blueprint/frozen.json', 'blueprint/frozen_layout.json',
          'blueprint/frozen.lock.json', 'blueprint/layout_areas.json')
BUILD_INPUTS = ('blueprint/build.py', 'blueprint/template.html',
                'blueprint/archive_template.html', 'blueprint/math-references.json')
CONTRACT_KEYS = ('id', 'title', 'statement', 'status', 'needs', 'assumptions',
                 'group', 'paper', 'paperLabel', 'legacyId')
# Filled from the reviewed current mathematical contract when this script was prepared.
CONTRACT_SHA256 = 'd452c40788727e22f45f7461a38a2308d980559d577a940f5bac2a26ff23d788'
SUPPORTING_TEXT = (
    'Supporting result, 6 Dec 2026: the independently accepted original regional-zero proof '
    'derives two separated physical windows under any common correction-norm envelope tending '
    'to zero and excludes every compact subset of the original unbroken native translation '
    'quotient. The complete-carrier theorem preserves the same supplied regional family A, '
    'every zero, full chord pair, original positive weight and supplied nonstationarity '
    'threshold, restricting only to one later common neck. '
    'originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts discharges '
    'carrier finiteness from the same OriginalLocalPacket and its actual four-chord '
    'equivalence, with no second datum or correction selection and no comparison with the '
    'old inverse bound. This supplies the inverse-independent compact-escape implication. '
    'The coherent C has not been constructed or literally identified with A by this result; '
    'the complete stated action remains Open. Supporting source, mathematical review and '
    'strict compiler evidence: evidence/native-trine-regional-escape.md and '
    'evidence/native-trine-regional-escape.json.')
SOURCE_CHECKS = [
    (FILES[0], 'TrineHeightGluingInverseFamily.exists_eventually_regionalZero_physicalMap_two_separations',
     'Both original nonstationary components, the same regional zeros on the retained tube, '
     'and a common norm envelope tending to zero; no bound relative to the old inverse.'),
    (FILES[1], 'TrineHeightGluingInverseFamily.eventually_regionalZero_recovery_outside_compact',
     'Any literal native recovery of the same original regional zero and arbitrary compact '
     'subsets of the original unbroken translation quotient; the original datum, positive '
     'weight, full chords, two component maps and opposing shifts are unchanged.'),
    (FILES[2], 'TrineRegionalFamilyData.exists_neck_quotient_outside_compacts',
     'The same supplied regional family A, complete finite broken-pair carrier, arbitrary '
     'prescribed compact sets, and a supplied nonstationarity threshold; only a later '
     'common ray is taken, preserving all quotient representatives.'),
    (FILES[3], 'originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts',
     'The same OriginalLocalPacket for F.data a derives complete-carrier finiteness using '
     'the actual four-full-chord equivalence; the same A, original weight and supplied '
     'nonstationarity threshold are retained without a new selector or a free finiteness hypothesis.'),
]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()


def json_read(raw):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, 'Duplicate JSON key: ' + key)
            value[key] = item
        return value
    def invalid(value):
        raise RuntimeError('Nonfinite JSON value: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def action_digest(node):
    ignored = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return sha(json.dumps({k: v for k, v in node.items() if k not in ignored},
                          ensure_ascii=False, sort_keys=True).encode())


def contract_digest(node):
    return sha(json.dumps({key: node[key] for key in CONTRACT_KEYS},
                          ensure_ascii=False, sort_keys=True).encode())


def scoped_path(repo, relative):
    path = repo / relative
    require(not path.is_symlink() and path.resolve().is_relative_to(repo.resolve()),
            'Unexpected symlink/path escape: ' + relative)
    return path


def atomic_write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.ecb52-atomic-tmp')
    require(not temporary.exists(), 'Refusing to overwrite an existing integration temporary')
    try:
        with temporary.open('xb') as stream:
            stream.write(data)
        os.replace(temporary, path)
    finally:
        if temporary.exists():
            temporary.unlink()


def main(args):
    repo = args.repo.resolve()
    require(re.fullmatch(r'[0-9a-f]{40}', args.expected_main) is not None, 'Pin the fetched latest main SHA')
    def git(*command):
        return subprocess.check_output(['git', '-C', str(repo), *command])
    original_head = git('rev-parse', 'HEAD').decode().strip()
    require(git('rev-parse', 'refs/remotes/origin/main').decode().strip() == args.expected_main,
            'origin/main does not match the explicitly reviewed latest-main pin')
    require(subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor',
                            args.expected_main, original_head], capture_output=True).returncode == 0,
            'First incorporate the fetched latest main in the integration branch')
    require(not git('diff', '--name-only', 'HEAD', '--', *CORE_METADATA, *GENERATED, *FROZEN, *BUILD_INPUTS).strip(),
            'Scoped tracked metadata has uncommitted changes; preserve/integrate them before applying this patch')
    review_bytes = args.artifact_review.read_bytes()
    review = json_read(review_bytes)
    require(review['status'] == 'packet-pass-provider-success-authenticated'
            and review['proof_source_commit'] == PROOF
            and review['reviewer_script_sha256'] == VERIFIER, 'Exact final artifact acceptance is required')
    require(review['owned_targets'] == 5 and review['owned_strict_artifact_parts'] == 30
            and review['audit']['origins'] == 4 and review['audit']['required_public'] == 13
            and review['audit']['required_kinds'] == {'theorem': 13}, 'Wrong accepted proof/audit inventory')
    require(set(review['audit']['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'},
            'Accepted audit contains a nonstandard axiom')
    require(type(review['audit']['declarations']) is int and review['audit']['declarations'] >= 13,
            'Missing actually observed declaration count')
    verifier_path = scoped_path(repo, EVIDENCE_DIR + '/verify_candidate.py')
    require(sha(verifier_path.read_bytes()) == VERIFIER, 'Durable reviewed verifier bytes differ')
    archive_hash = hashlib.file_digest(args.archive.open('rb'), 'sha256').hexdigest()
    require(archive_hash == review['zip_sha256'], 'Accepted provider archive bytes differ')
    independent_bytes = args.independent_review.read_bytes()
    independent = json_read(independent_bytes)
    require(independent['schema'] == 'native-trine-regional-escape-independent-acceptance/v2'
            and independent['status'] == 'pass' and independent['independent'] is True
            and isinstance(independent['reviewer'], str) and independent['reviewer'].strip(),
            'A separate independent final-artifact reviewer pass is required')
    for key, expected in (
        ('proof_source_commit', PROOF), ('verifier_sha256', VERIFIER),
        ('artifact_review_sha256', sha(review_bytes)), ('archive_sha256', archive_hash),
        ('run_id', review['run_id'])):
        require(independent[key] == expected, 'Independent reviewer does not bind this packet: ' + key)
    report_path = Path(independent['report_path'])
    if not report_path.is_absolute():
        report_path = args.independent_review.parent / report_path
    report_bytes = report_path.read_bytes()
    require(sha(report_bytes) == independent['report_sha256'], 'Independent report bytes differ')
    source_bindings = {}
    with zipfile.ZipFile(args.archive) as archive:
        infos = archive.infolist()
        names = [entry.filename for entry in infos if not entry.is_dir()]
        require(len(names) == len(set(names)), 'Duplicate ZIP member')
        for entry in infos:
            path = PurePosixPath(entry.filename)
            require(not path.is_absolute() and '..' not in path.parts
                    and not stat.S_ISLNK(entry.external_attr >> 16), 'Unsafe ZIP member')
        manifest = json_read(archive.read('manifest.json'))
        require(manifest['source_commit'] == PROOF and manifest['candidate_complete'] is True
                and int(manifest['run_id']) == review['run_id'], 'Accepted manifest identity differs')
        # These three exact members supply the integration tree's dependency guard.
        guard_members = ('current-closure.json', 'ci-bootstrap/source-config-before.json',
                         'ci-bootstrap/source-config-after.json')
        for name in guard_members:
            data = archive.read(name)
            require(manifest['files'][name] == {'bytes': len(data), 'sha256': sha(data)},
                    'Manifest does not bind integration guard member: ' + name)
        nodes = json_read(archive.read('current-closure.json'))
        snapshot = json_read(archive.read('ci-bootstrap/source-config-before.json'))
        require(snapshot == json_read(archive.read('ci-bootstrap/source-config-after.json')),
                'Accepted source/configuration inventory is unstable')
        for module, node in nodes.items():
            if node['root'] != LOGICAL:
                continue
            relative = module.replace('.', '/') + '.lean'
            require(node['source'] == LOGICAL + '/' + relative, 'Unexpected accepted project source path')
            source_bindings[relative] = snapshot[node['source']]
        for relative in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
            source_bindings[relative] = snapshot[LOGICAL + '/' + relative]
    require(len(source_bindings) - 3 == review['project_receipts'], 'Accepted project-source coverage differs')
    for path, digest in EXPECTED_SOURCES.items():
        require(source_bindings[path] == digest and sha(git('show', PROOF + ':' + path)) == digest,
                'Initial compact-escape proof source identity differs: ' + path)
    def check_sources():
        for path, digest in source_bindings.items():
            require(sha(scoped_path(repo, path).read_bytes()) == digest,
                    'Current proposed tree changed an accepted imported source/configuration: ' + path)
    check_sources()
    originals = {}
    def read(relative):
        data = scoped_path(repo, relative).read_bytes()
        originals.setdefault(relative, data)
        return data
    milestone_before = json_read(read(CORE_METADATA[0]))
    audit_before = json_read(read(CORE_METADATA[1]))
    catalogue_before = json_read(read('blueprint/atomic/catalogue.json'))
    milestones, audit = copy.deepcopy(milestone_before), copy.deepcopy(audit_before)
    catalogue = copy.deepcopy(catalogue_before)
    candidates = [node for node in milestones['nodes'] if node['id'] == ACTION]
    require(len(candidates) == 1, 'Expected exactly the claimed compact-escape action')
    node = candidates[0]
    require(node['status'] == 'open' and contract_digest(node) == CONTRACT_SHA256,
            'The reviewed mathematical contract changed; obtain a new source-contract review')
    require(SUPPORT_KEY not in audit, 'This supporting evidence is already integrated; do not duplicate it')
    require(audit['activeContracts'][ACTION]['nodeSha256'] == action_digest(node),
            'Existing target source-review digest is already stale')
    catalogue_candidates = [item for item in catalogue['nodes'] if item['id'] == ACTION]
    require(len(catalogue_candidates) == 1 and catalogue_candidates[0] == node,
            'The claimed active action must exactly equal its existing atomic catalogue record')
    for path in FILES:
        if path not in node['files']:
            node['files'].append(path)
    require(SUPPORTING_TEXT not in node['evidence'], 'Supporting paragraph already present')
    node['evidence'] += ' ' + SUPPORTING_TEXT
    catalogue_node = catalogue_candidates[0]
    catalogue_node['files'] = copy.deepcopy(node['files'])
    catalogue_node['evidence'] = node['evidence']
    require(catalogue_node == node, 'The claimed active action differs from its proposed catalogue record')
    contract = audit['activeContracts'][ACTION]
    require(SUPPORT_KEY not in contract['reviewBasis'], 'Supporting review basis already exists')
    contract['reviewBasis'].append(SUPPORT_KEY)
    for path, declaration, hypotheses in SOURCE_CHECKS:
        body = scoped_path(repo, path).read_text()
        matches = [index for index, line in enumerate(body.splitlines(), 1)
                   if re.match(r'^(?:public\s+)?theorem\s+' + re.escape(declaration) + r'\b', line)]
        require(len(matches) == 1, 'Expected one source declaration: ' + declaration)
        require(not any(item.get('path') == path and item.get('declaration') == declaration
                        for item in contract['sourceChecks']), 'Supporting source check already present')
        contract['sourceChecks'].append({
            'path': path, 'declaration': declaration, 'line': matches[0],
            'sourceSha256': EXPECTED_SOURCES[path], 'materialHypotheses': hypotheses,
            'role': 'supporting implication; full coherent-family action remains Open'})
    contract['nodeSha256'] = action_digest(node)
    for path, digest in EXPECTED_SOURCES.items():
        require(path not in audit['sourceSha256'] or audit['sourceSha256'][path] == digest,
                'An existing source-audit binding conflicts with the accepted proof')
        audit['sourceSha256'][path] = digest
    counts = dict(Counter(item['status'] for item in milestones['nodes']))
    node_count = len(milestones['nodes'])
    edge_count = sum(len(item['needs']) for item in milestones['nodes'])
    require(audit['statusCounts'] == counts and audit['activeNodeCount'] == node_count
            and audit['activeEdgeCount'] == edge_count, 'Current source-audit totals are already inconsistent')
    run = review['run_id']
    audit[SUPPORT_KEY] = {
        'date': '2026-12-06', 'actions': [ACTION], 'proofSourceCommit': PROOF,
        'change': 'Accepted supplied-family compact-escape support only. The full coherent-family action remains Open; no mathematical contract, prerequisite, status or frozen layout changes.',
        'verification': EVIDENCE_DOC, 'compilerEvidence': EVIDENCE_RECEIPT,
        'compilerRun': run, 'independentAcceptanceSha256': sha(independent_bytes),
        'artifactReviewSha256': sha(review_bytes), 'providerArchiveSha256': archive_hash,
        'verificationBoundary': 'Five original compact-escape roots freshly strict with recursive current-source bindings, exact provider archive and separate independent final review. Coherent C construction and its literal attachment remain separate.',
    }
    require(milestones['meta'] == milestone_before['meta'], 'Unexpected milestone metadata change')
    for earlier, later in zip(milestone_before['nodes'], milestones['nodes']):
        if earlier['id'] != ACTION:
            require(earlier == later, 'Another action record changed')
        else:
            require({k: v for k, v in earlier.items() if k not in {'files', 'evidence'}} ==
                    {k: v for k, v in later.items() if k not in {'files', 'evidence'}},
                    'Compact-escape contract/status/prerequisites changed')
    require({k: v for k, v in catalogue_before.items() if k != 'nodes'} ==
            {k: v for k, v in catalogue.items() if k != 'nodes'},
            'Unrelated atomic catalogue section changed')
    require(len(catalogue_before['nodes']) == len(catalogue['nodes']),
            'Atomic catalogue record count changed')
    for earlier, later in zip(catalogue_before['nodes'], catalogue['nodes']):
        if earlier['id'] != ACTION:
            require(earlier == later, 'Another atomic catalogue record changed')
        else:
            require({k: v for k, v in earlier.items() if k not in {'files', 'evidence'}} ==
                    {k: v for k, v in later.items() if k not in {'files', 'evidence'}},
                    'Compact-escape catalogue contract/status/prerequisites changed')
    for key in audit_before['activeContracts']:
        if key != ACTION:
            require(audit_before['activeContracts'][key] == audit['activeContracts'][key], 'Another action audit changed')
    doc = read(EVIDENCE_DOC).decode()
    marker = '## Validation boundary\n'
    require(doc.count(marker) == 1, 'Expected one documentation validation boundary')
    doc_prefix, _ = doc.split(marker)
    validation = (
        f'## Validation boundary\n\n'
        f'Immutable proof `{PROOF}` passed fresh strict validation of all five owned roots '
        f'in [run {run}](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/{run}). '
        f'The provider-authenticated archive and all thirty owned output parts passed the '
        f'frozen independent verifier `{VERIFIER}` and a separate independent final review.\n\n'
        f'The actual four-origin audit checked {review["audit"]["declarations"]} declarations, '
        f'including {review["audit"]["private_declarations"]} private declarations, and all thirteen '
        f'required exported theorem heads. Its recursive axioms are confined to `propext`, '
        f'`Classical.choice` and `Quot.sound`.\n\n'
        f'The accepted closure contains {review["project_receipts"]} project receipts and '
        f'{review["external_inherited_cache_modules"]} pinned external cache modules. '
        f'Inherited exact-source dependencies are not described as freshly replayed proof kernels. '
        f'The current integration tree was rechecked against every imported project source and '
        f'the three build configuration files in the accepted archive. Additive continuity '
        f'work is outside this proof and this evidence.\n\n'
        f'[Compiler receipt](native-trine-regional-escape.json), '
        f'[exact artifact review](native-trine-regional-escape/accepted-artifact-review.json), '
        f'and [independent acceptance](native-trine-regional-escape/reviews/final-artifact-acceptance.md) '
        f'record the evidence. The full coherent-family action remains Open. '
        f'Validation-only PR #25 must be closed without merging.\n')
    doc_after = (doc_prefix + validation).encode()
    readme = read('README.md').decode()
    pattern = (r'(?m)^The displayed blueprint contains \*\*\d+ atomic actions and \d+ arrows\*\*, '
               r'the full prerequisite closure of target: \*\*[^\n]*?\*\*\.')
    labels = [('proved', 'Formalized'), ('open', 'Open'), ('conditional', 'Conditional'), ('partial', 'Partial')]
    count_text = ', '.join(f'{counts[key]} {label}' for key, label in labels if counts.get(key))
    # Keep the existing natural-language conjunction convention.
    parts = count_text.split(', ')
    if len(parts) > 1:
        count_text = ', '.join(parts[:-1]) + ' and ' + parts[-1]
    replacement = (f'The displayed blueprint contains **{node_count} atomic actions and {edge_count} arrows**, '
                   f'the full prerequisite closure of target: **{count_text}**.')
    readme_after, substitutions = re.subn(pattern, replacement, readme)
    require(substitutions == 1, 'Expected one current README count paragraph; historical text is untouched')
    coordination = read('blueprint/coordination.md').decode()
    paragraphs = coordination.split('\n\n')
    claim_indices = [i for i, paragraph in enumerate(paragraphs)
                     if paragraph.startswith('Active Codex local-S regional compact-escape lane')
                     and 'session `ecb52`' in paragraph and f'`{ACTION}`' in paragraph]
    require(len(claim_indices) == 1, 'Expected the one active compact-escape claim to release')
    claim_index = claim_indices[0]
    paragraphs[claim_index] = (
        'Completed Codex local-S regional compact-escape lane (6 Dec, session `ecb52`, '
        'PR #24; claim RELEASED): the inverse-independent original regional-zero compact-escape '
        'proof and same-OriginalLocalPacket complete-carrier attachment are accepted. Five '
        f'fresh strict roots at `{PROOF}`, thirty owned output parts, the exhaustive four-origin/'
        f'{review["audit"]["declarations"]}-declaration/thirteen-public-theorem standard-three audit, '
        'and separate mathematical and provider-bound artifact reviews passed. For the same '
        'supplied regional family and nonstationarity threshold, one later common neck avoids '
        'arbitrary compact subsets of the original unbroken native quotients; no inverse-bound '
        'comparison or second selection is required. '
        f'`{ACTION}` remains Open until the actual coherent C is constructed and literally '
        'attached. [Source and handoff](evidence/native-trine-regional-escape.md) · '
        '[Accepted receipt](evidence/native-trine-regional-escape.json). '
        'The separately claimed regional native-continuity work is not part of this acceptance.')
    coordination_after = '\n\n'.join(paragraphs).encode()
    remaining_before = coordination.split('\n\n'); remaining_before.pop(claim_index)
    remaining_after = coordination_after.decode().split('\n\n'); remaining_after.pop(claim_index)
    require(remaining_before == remaining_after, 'Another coordination claim changed')
    # Preserve the attestation bytes exactly; the receipt names its durable report copy.
    receipt = {
        'schema': 'native-trine-regional-escape-support/v1', 'date': '2026-12-06',
        'status': 'strict-compiler-and-independent-artifact-review-passed',
        'proofSourceCommit': PROOF, 'supportingActions': [ACTION], 'blueprintStatusChanges': [],
        'compilerRun': run, 'verifierSha256': VERIFIER, 'providerArchiveSha256': archive_hash,
        'artifactReview': REVIEW_COPY, 'artifactReviewSha256': sha(review_bytes),
        'independentAcceptance': INDEPENDENT_COPY,
        'independentAcceptanceSha256': sha(independent_bytes), 'independentReport': REPORT_COPY,
        'independentReportSha256': sha(report_bytes),
        'sourceChecks': [{'path': path, 'sourceSha256': digest, 'freshStrictCheck': True}
                         for path, digest in EXPECTED_SOURCES.items()],
        'observedAudit': review['audit'],
        'integrationSourceGuard': {
            'projectModules': len(source_bindings) - 3,
            'configurationFiles': ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json'],
            'sourceBindingsSha256': sha(json.dumps(source_bindings, sort_keys=True, separators=(',', ':')).encode()),
            'integrationBaseMain': args.expected_main,
            'scope': 'Every imported project file and configuration equals the accepted provider archive; unrelated additive files are excluded.'},
        'scope': 'The same supplied original regional family escapes compact quotients, with complete-carrier finiteness derived from the same original packet. This does not construct or attach the coherent family C, a collar, or the unconditional main theorem.',
    }
    writes = {
        CORE_METADATA[0]: json_bytes(milestones),
        'blueprint/atomic/catalogue.json': json_bytes(catalogue),
        'README.md': readme_after.encode(), 'blueprint/coordination.md': coordination_after,
        EVIDENCE_DOC: doc_after, EVIDENCE_RECEIPT: json_bytes(receipt),
        REVIEW_COPY: review_bytes, INDEPENDENT_COPY: independent_bytes, REPORT_COPY: report_bytes,
    }
    for relative, content in ((EVIDENCE_DOC, doc_after), (EVIDENCE_RECEIPT, writes[EVIDENCE_RECEIPT]),
                              (REVIEW_COPY, review_bytes), (INDEPENDENT_COPY, independent_bytes),
                              (REPORT_COPY, report_bytes),
                              (EVIDENCE_DIR + '/verify_candidate.py', verifier_path.read_bytes())):
        key = relative.removeprefix('blueprint/')
        audit['reviewFiles'][key] = sha(content)
    allowed_audit_keys = {'activeContracts', 'sourceSha256', 'reviewFiles', SUPPORT_KEY}
    require({k: v for k, v in audit_before.items() if k not in allowed_audit_keys} ==
            {k: v for k, v in audit.items() if k not in allowed_audit_keys}, 'Unrelated source-audit section changed')
    writes[CORE_METADATA[1]] = json_bytes(audit)
    for relative in writes:
        path = scoped_path(repo, relative)
        originals.setdefault(relative, path.read_bytes() if path.exists() else None)
        if relative not in CORE_METADATA and relative != EVIDENCE_DOC and path.exists():
            require(originals[relative] == writes[relative], 'Refusing to overwrite different prior evidence: ' + relative)
    guard_before = {relative: read(relative) for relative in (*FROZEN, *BUILD_INPUTS)}
    for relative in GENERATED:
        read(relative)
    plan = {
        'scope': 'Only accepted compact-escape supporting evidence; full action remains Open.',
        'proofSourceCommit': PROOF, 'integrationHead': original_head,
        'expectedMain': args.expected_main, 'action': ACTION, 'statusBefore': 'open', 'statusAfter': 'open',
        'unchangedContractSha256': CONTRACT_SHA256,
        'nodeFieldsChanged': ['files', 'evidence'], 'sourceChecksAdded': len(SOURCE_CHECKS),
        'matchingAtomicCatalogueFieldsChanged': ['files', 'evidence'],
        'reviewBasisAdded': SUPPORT_KEY, 'countsUnchanged': counts,
        'READMECurrentCounts': replacement, 'historicalREADMEParagraphsChanged': False,
        'otherCoordinationClaimsChanged': False, 'importedProjectFilesRechecked': len(source_bindings) - 3,
        'writes': {relative: {'beforeSha256': sha(originals[relative]) if originals[relative] is not None else None,
                             'afterSha256': sha(content)} for relative, content in writes.items()},
        'rebuild': [sys.executable, 'blueprint/build.py'],
        'noRelayout': True, 'newContinuitySourcesIncluded': False,
    }
    print(json.dumps(plan, ensure_ascii=False, indent=2))
    if not args.apply:
        return
    def check_unchanged():
        require(git('rev-parse', 'HEAD').decode().strip() == original_head, 'Integration HEAD changed')
        for relative, before in originals.items():
            path = scoped_path(repo, relative)
            now = path.read_bytes() if path.exists() else None
            require(now == before, 'Scoped file changed after planning: ' + relative)
    check_unchanged()
    check_sources()
    try:
        for relative, content in writes.items():
            atomic_write(scoped_path(repo, relative), content)
        subprocess.run([sys.executable, 'blueprint/build.py'], cwd=repo, check=True)
        for relative, before in guard_before.items():
            require(scoped_path(repo, relative).read_bytes() == before, 'Frozen/build input changed: ' + relative)
        for relative in ('blueprint/archived.html', 'blueprint/bundled.html'):
            require(scoped_path(repo, relative).read_bytes() == originals[relative], 'Historical generated page changed')
        require(git('rev-parse', 'HEAD').decode().strip() == original_head, 'Integration HEAD changed during rebuild')
        check_sources()
        for relative, content in writes.items():
            require(scoped_path(repo, relative).read_bytes() == content, 'Generated rebuild changed source metadata')
    except BaseException:
        # Roll back only our explicit metadata/evidence/output paths.
        for relative in (*writes, *GENERATED):
            before = originals[relative]
            path = scoped_path(repo, relative)
            if before is None:
                if path.exists():
                    path.unlink()
            else:
                atomic_write(path, before)
        raise
    print('Applied accepted supporting metadata and rebuilt the actual frozen blueprint; no commit or publication performed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean'))
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--artifact-review', type=Path, required=True)
    parser.add_argument('--independent-review', type=Path, required=True)
    parser.add_argument('--expected-main', required=True)
    parser.add_argument('--apply', action='store_true')
    main(parser.parse_args())
