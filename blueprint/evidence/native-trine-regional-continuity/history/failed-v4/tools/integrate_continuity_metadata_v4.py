#!/usr/bin/env python3
"""Gated, two-action Conditional integration for the accepted coherent consumers.

Default: validate all evidence/current-tree guards and print a proposed patch
summary without changing the repository. --apply performs only the listed
metadata/evidence writes, then invokes the ordinary frozen blueprint rebuild.
This program never fetches, commits, pushes, merges, or changes a Lean source.

Required independent-review JSON:
  schema: native-trine-regional-continuity-independent-acceptance/v4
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

PROOF = '0695576bfe0dd96ab302df074eccced557fc11ce'
VERIFIER = '24a482e6acb3cd06aa62b8c614b6ac1ec8387c49e20e867cc369c0293ff2cc5f'
ACTIONS = ('collar-coverage--trine-coherent-compact-escape', 'gluing-smoothness--trine-coherent-native-continuity')
SUPPORT_KEY = 'nativeTrineCoherentConsumerApplications'
LOGICAL = '/workspace/scratch/33b22a72589c/unit-vector-flows-lean'
EVIDENCE_DIR = 'blueprint/evidence/native-trine-regional-continuity'
EVIDENCE_DOC = 'blueprint/evidence/native-trine-regional-continuity.md'
EVIDENCE_RECEIPT = 'blueprint/evidence/native-trine-regional-continuity.json'
REVIEW_COPY = EVIDENCE_DIR + '/accepted-artifact-review.json'
INDEPENDENT_COPY = EVIDENCE_DIR + '/independent-artifact-acceptance.json'
REPORT_COPY = EVIDENCE_DIR + '/reviews/final-artifact-acceptance.md'
FILES = ['JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean',
 'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean',
 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean',
 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean']
EXPECTED_SOURCES = {'JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean': '55f555f49e76323d93e8e8d05e3e9f0e91981fb64c593e58e84afce6fd5dfe3e',
 'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean': '187ce6d5b323b5fb45ba27424f5f1cd3bcdb187e5af5e57effbed5c4d29944f8',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean': 'af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean': 'd3c436a7f9763d05494650cded754c3ce27f3949ce204738b75dabd23385443d',
 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean': '181b8787509de7abb4e762fb6c15576872b57d9a95c1c2cf447611c75735071e',
 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean': '4649ba30f4529321b83d0ac88af2ca8374705e7431667fdc7399f5959e51875f',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean': 'f5104181ad3a98419cf84a0183c73128606798767cad7e2a932791324a9e7f14'}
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
MUTABLE_NODE_FIELDS = {'status', 'conditionalOn', 'files', 'evidence'}
FIRST_SUPPORT_KEY = 'nativeTrineRegionalEscapeSupportingResults'
FIRST_PROOF = '606d2ee896863f8fd3dd06431d2fc5ab3e766b1f'
FIRST_VERIFIER = 'bd949fd7d3c2160a64932dc0a3543e0b73dc960fdc9d9aa85a92d0ddb6a895fe'
FIRST_EVIDENCE = (
    'blueprint/evidence/native-trine-regional-escape.md',
    'blueprint/evidence/native-trine-regional-escape.json',
    'blueprint/evidence/native-trine-regional-escape/accepted-artifact-review.json',
    'blueprint/evidence/native-trine-regional-escape/independent-artifact-acceptance.json',
    'blueprint/evidence/native-trine-regional-escape/reviews/final-artifact-acceptance.md',
    'blueprint/evidence/native-trine-regional-escape/verify_candidate.py',
)
SOURCE_REVIEW_FILE = EVIDENCE_DIR + '/reviews/coherent-bridges-and-producer-domain-corrected.md'
SOURCE_REVIEW_SHA256 = '3c80ee91c7b27c6ae5f18489733947a4eebe07002d11a0b0a9a42a75ab404286'
CONTRACT_SHA256 = {'collar-coverage--trine-coherent-compact-escape': '717925e72e90bc1662c8268ed6736cbd8708368a7b964c4e1c46a6069666647c',
 'gluing-smoothness--trine-coherent-native-continuity': '34bdcbd0fc66fd4447174405a939097591fd6068688b2d79c9bcab35f364dbb4'}
CONDITIONAL_PREMISE = {'node': 'strip-gluing--trine-coherent-corrections',
 'hypothesis': 'The same once-selected coherent local-S correction family C over the original selected '
               'datum, weight, rate, complete matching-pair carrier, original packets, offsets, branches and '
               'source gauges, with its common constants and neck, its selected corrections and vanishing '
               'exponential bound, and its fixed-source coordinate continuity, as specified by '
               'strip-gluing--trine-coherent-corrections. All conclusions restrict this same C; no family or '
               'slices are selected again.'}
FILES_BY_ACTION = {'collar-coverage--trine-coherent-compact-escape': ['JainFirst/Pairwise/NativeTrineCoherentEscape.lean',
                                                    'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean'],
 'gluing-smoothness--trine-coherent-native-continuity': ['JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean',
                                                         'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean']}
APPLICATION_TEXT = {'collar-coverage--trine-coherent-compact-escape': 'Conditional application, 6 Dec 2026: the independently '
                                                   'accepted literal coherent-family bridge applies the '
                                                   'regional compact-escape theorem to C.toRegionalFamily, '
                                                   'whose packet, offset, correction, branch geometry and '
                                                   'neck are the original selected ones by definitional '
                                                   'equality. For the same OriginalLocalPacket, original '
                                                   'positive weight and rate, every member of the complete '
                                                   'broken-pair carrier and arbitrary compact sets in the '
                                                   'original full-chord native quotients are covered. The '
                                                   'theorem preserves the supplied nonstationarity threshold '
                                                   'and witnesses and only takes a later common neck. A '
                                                   'companion derives a common nonstationarity threshold '
                                                   'from C and the original packet, without changing that '
                                                   "adjacent action's status. No comparison with the old "
                                                   'inverse bound or new family selection is required. This '
                                                   'discharges the stated application for the same supplied '
                                                   'C; the sole conditional input is the '
                                                   'coherent-corrections producer, whose upstream same-slice '
                                                   'inverse premise remains unchanged. No injectivity, '
                                                   'fullness, properness, collar, or unconditional existence '
                                                   'conclusion is asserted. Exact source, statement review '
                                                   'and compiler evidence: '
                                                   'evidence/native-trine-regional-continuity.md and '
                                                   'evidence/native-trine-regional-continuity.json.',
 'gluing-smoothness--trine-coherent-native-continuity': 'Conditional application, 6 Dec 2026: the '
                                                        'independently accepted literal coherent-family '
                                                        'bridge obtains the required fixed-source coordinate '
                                                        'continuity directly from C.continuous_carried by '
                                                        'the original continuous subtype inclusion. It '
                                                        'applies the regional full-square consumer to '
                                                        'C.regionalZero, retaining the exact original '
                                                        'packet, offset and selected correction, and proves '
                                                        'continuity of the literal (originalPacket '
                                                        '...).tube.map (C.correction ...) on the entire '
                                                        'compactified square. The same native recoveries are '
                                                        'continuous, and their original quotient classes are '
                                                        'continuous under supplied nonstationarity '
                                                        'witnesses. The tube theorem retains its entire '
                                                        'original radius; the generic local consumer also '
                                                        'allows smaller actual open coordinate '
                                                        'neighborhoods. No new coordinate-continuity, '
                                                        'smooth-recovery, PDE or inverse-estimate premise is '
                                                        'added by the bridge. This discharges the stated '
                                                        'application for the same supplied C; the sole '
                                                        'conditional input is the coherent-corrections '
                                                        'producer, whose upstream same-slice inverse premise '
                                                        'remains unchanged. Exact source, statement review '
                                                        'and compiler evidence: '
                                                        'evidence/native-trine-regional-continuity.md and '
                                                        'evidence/native-trine-regional-continuity.json.'}
SOURCE_CHECKS = {'collar-coverage--trine-coherent-compact-escape': [{'path': 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean',
                                                     'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_nonstationaryNeck_of_originalLocalPacket',
                                                     'sourceName': 'exists_nonstationaryNeck_of_originalLocalPacket',
                                                     'materialHypotheses': 'The same supplied coherent C, '
                                                                           'same selected '
                                                                           'OriginalLocalPacket, and '
                                                                           'original positive rate and '
                                                                           'weight. Complete-carrier '
                                                                           'finiteness is derived from that '
                                                                           'packet; the same '
                                                                           'C.toRegionalFamily recoveries '
                                                                           'gain one common nonstationarity '
                                                                           'threshold.',
                                                     'role': 'companion result only; no adjacent '
                                                             'nonstationarity-node promotion'},
                                                    {'path': 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean',
                                                     'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.exists_neck_quotient_outside_compacts_of_originalLocalPacket',
                                                     'sourceName': 'exists_neck_quotient_outside_compacts_of_originalLocalPacket',
                                                     'materialHypotheses': 'The same C and '
                                                                           'OriginalLocalPacket, original '
                                                                           'positive rate/weight, supplied '
                                                                           'common neck and exact '
                                                                           'nonstationarity witnesses, and '
                                                                           'arbitrary compact sets over full '
                                                                           'original chord pairs. The output '
                                                                           'only increases that supplied '
                                                                           'neck and preserves '
                                                                           'C.toRegionalFamily and those '
                                                                           'witnesses.',
                                                     'role': 'full compact-escape application for the '
                                                             'supplied C'}],
 'gluing-smoothness--trine-coherent-native-continuity': [{'path': 'JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean',
                                                          'declaration': 'JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuousOn_splicedCompactTube',
                                                          'sourceName': 'TrineHeightGluingSplicedSourceData.continuousOn_splicedCompactTube',
                                                          'materialHypotheses': 'The original spliced source '
                                                                                'data S, a continuous neck '
                                                                                'parameter into its produced '
                                                                                'ray, and an actual supplied '
                                                                                'original packet at each '
                                                                                'parameter. Joint continuity '
                                                                                'covers the full '
                                                                                'compactified source and the '
                                                                                'unchanged displacement ball '
                                                                                'of radius I.radius; packet '
                                                                                'choices need not be '
                                                                                'continuous.',
                                                          'role': 'regional geometric consumer; exact C '
                                                                  'attachment is checked below'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean',
                                                          'declaration': 'JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap',
                                                          'sourceName': 'TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap',
                                                          'materialHypotheses': 'Nonnegative original '
                                                                                'weight, an original base '
                                                                                'packet, a continuous '
                                                                                'parameter into the same '
                                                                                'gauge neighborhood, and '
                                                                                'continuous coordinates of '
                                                                                'the supplied original zeros '
                                                                                'through S.sourceEquiv. The '
                                                                                'conclusion is continuity of '
                                                                                'their literal maps on the '
                                                                                'entire compactified square, '
                                                                                'including both ends.',
                                                          'role': 'regional geometric consumer; exact C '
                                                                  'attachment is checked below'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean',
                                                          'declaration': 'JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_quotient_on_ray',
                                                          'sourceName': 'TrineHeightGluingSplicedSourceData.continuous_regionalZero_quotient_on_ray',
                                                          'materialHypotheses': 'The same supplied '
                                                                                'regional-zero family on Ici '
                                                                                'N with S.neck <= N, '
                                                                                'continuous fixed-source '
                                                                                'coordinates on every '
                                                                                'pulled-back original gauge '
                                                                                'neighborhood, an already '
                                                                                'supplied native family with '
                                                                                'literal map equality, and '
                                                                                'its supplied '
                                                                                'nonstationarity witnesses. '
                                                                                'The original quotient '
                                                                                'projection retains every '
                                                                                'representative.',
                                                          'role': 'regional geometric consumer; exact C '
                                                                  'attachment is checked below'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean',
                                                          'declaration': 'JainFirst.Pairwise.TrineAmbient.TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates',
                                                          'sourceName': 'TrineHeightGluingSplicedSourceData.continuous_regionalZero_physicalMap_on_ray_of_local_coordinates',
                                                          'materialHypotheses': 'For each base neck, some '
                                                                                'actual open neighborhood U '
                                                                                'containing it and lying '
                                                                                'inside that same original '
                                                                                'gauge neighborhood, with '
                                                                                'continuous original '
                                                                                'fixed-source coordinates '
                                                                                'restricted to U. The same '
                                                                                'zeros, packets, gauges, '
                                                                                'offsets, radius and weight '
                                                                                'give full-square physical '
                                                                                'continuity on the later '
                                                                                'ray; no whole-neighborhood '
                                                                                'or center-only continuity '
                                                                                'substitute is assumed.',
                                                          'role': 'regional geometric consumer; exact C '
                                                                  'attachment is checked below'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                          'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_regionalSourceCoordinates',
                                                          'sourceName': 'continuous_regionalSourceCoordinates',
                                                          'materialHypotheses': 'The same C, branch, and '
                                                                                'arbitrary later ray. The '
                                                                                'original source-parameter '
                                                                                'inclusion restricts '
                                                                                'C.continuous_carried; no '
                                                                                'additional '
                                                                                'coordinate-continuity '
                                                                                'premise is assumed.',
                                                          'role': 'literal discharge of the regional '
                                                                  'coordinate premise'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                          'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_physicalMap',
                                                          'sourceName': 'continuous_physicalMap',
                                                          'materialHypotheses': 'The same supplied C and '
                                                                                'branch on any later ray. '
                                                                                'The conclusion is '
                                                                                'continuity of the original '
                                                                                'packet tube.map at '
                                                                                'C.correction on the full '
                                                                                'compactified square, with '
                                                                                'original datum, weight, '
                                                                                'source gauges and radius.',
                                                          'role': 'full physical-continuity application for '
                                                                  'the supplied C'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                          'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_recoveredStrip',
                                                          'sourceName': 'continuous_recoveredStrip',
                                                          'materialHypotheses': 'The same C, branch and '
                                                                                'later ray, with original '
                                                                                'positive rate/weight. The '
                                                                                'all-packet regional '
                                                                                'recovery gives the same '
                                                                                'native strip, and its map '
                                                                                'identity is definitional; '
                                                                                'no new recovery premise is '
                                                                                'assumed.',
                                                          'role': 'literal native-recovery continuity; '
                                                                  'adjacent recovery-node status unchanged'},
                                                         {'path': 'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                          'declaration': 'JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily.continuous_quotient',
                                                          'sourceName': 'continuous_quotient',
                                                          'materialHypotheses': 'The same C.toRegionalFamily '
                                                                                'native recoveries and '
                                                                                'supplied nonstationarity '
                                                                                'witnesses on the later ray, '
                                                                                'using the original '
                                                                                'stripPoint projection and '
                                                                                'original translation '
                                                                                'quotient.',
                                                          'role': 'companion original-quotient continuity; '
                                                                  'no other action promotion'}]}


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
    ignored = MUTABLE_NODE_FIELDS | {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    return sha(json.dumps({key: value for key, value in node.items() if key not in ignored},
                          ensure_ascii=False, sort_keys=True).encode())


def scoped_path(repo, relative):
    path = repo / relative
    require(not path.is_symlink() and path.resolve().is_relative_to(repo.resolve()),
            'Unexpected symlink/path escape: ' + relative)
    return path


def atomic_write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.ecb52-continuity-atomic-tmp')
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
    require(review['owned_targets'] == 7 and review['owned_strict_artifact_parts'] == 42
            and review['audit']['origins'] == 6 and review['audit']['required_public'] == 24
            and review['audit']['required_kinds'] == {'theorem': 20, 'definition': 4}, 'Wrong accepted proof/audit inventory')
    require(set(review['audit']['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'},
            'Accepted audit contains a nonstandard axiom')
    require(type(review['audit']['declarations']) is int and review['audit']['declarations'] >= 24,
            'Missing actually observed declaration count')
    verifier_path = scoped_path(repo, EVIDENCE_DIR + '/verify_candidate.py')
    require(sha(verifier_path.read_bytes()) == VERIFIER, 'Durable reviewed verifier bytes differ')
    archive_hash = hashlib.file_digest(args.archive.open('rb'), 'sha256').hexdigest()
    require(archive_hash == review['zip_sha256'], 'Accepted provider archive bytes differ')
    independent_bytes = args.independent_review.read_bytes()
    independent = json_read(independent_bytes)
    require(independent['schema'] == 'native-trine-regional-continuity-independent-acceptance/v4'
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
                'Submitted native-continuity proof source identity differs: ' + path)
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
    milestones, audit, catalogue = (copy.deepcopy(milestone_before), copy.deepcopy(audit_before),
                                    copy.deepcopy(catalogue_before))
    require(SUPPORT_KEY not in audit, 'These conditional applications are already integrated')
    require(FIRST_SUPPORT_KEY in audit, 'Integrate the accepted first compact-escape support before these applications')
    first_preserved = {relative: read(relative) for relative in FIRST_EVIDENCE}
    first_receipt = json_read(first_preserved[FIRST_EVIDENCE[1]])
    require(first_receipt['proofSourceCommit'] == FIRST_PROOF
            and first_receipt['verifierSha256'] == FIRST_VERIFIER
            and first_receipt['status'] == 'strict-compiler-and-independent-artifact-review-passed'
            and first_receipt['blueprintStatusChanges'] == [], 'First generic proof acceptance differs')
    require(sha(first_preserved[FIRST_EVIDENCE[2]]) == first_receipt['artifactReviewSha256']
            and sha(first_preserved[FIRST_EVIDENCE[3]]) == first_receipt['independentAcceptanceSha256']
            and sha(first_preserved[FIRST_EVIDENCE[4]]) == first_receipt['independentReportSha256']
            and sha(first_preserved[FIRST_EVIDENCE[5]]) == FIRST_VERIFIER,
            'First accepted evidence bytes differ')
    source_review_bytes = read(SOURCE_REVIEW_FILE)
    require(sha(source_review_bytes) == SOURCE_REVIEW_SHA256, 'The independently reviewed two-action statement report differs')
    before_nodes = {item['id']: item for item in milestone_before['nodes']}
    current_nodes = {item['id']: item for item in milestones['nodes']}
    require(len(before_nodes) == len(milestone_before['nodes']), 'Duplicate active action')
    producer = current_nodes[CONDITIONAL_PREMISE['node']]
    require(producer['status'] == 'conditional',
            'The coherent producer status changed; review the application status before integrating')
    counts_before = dict(Counter(item['status'] for item in milestones['nodes']))
    node_count = len(milestones['nodes'])
    edge_count = sum(len(item['needs']) for item in milestones['nodes'])
    require(audit['statusCounts'] == counts_before and audit['activeNodeCount'] == node_count
            and audit['activeEdgeCount'] == edge_count, 'Current source-audit totals are inconsistent')
    for action in ACTIONS:
        node = current_nodes[action]
        require(node['status'] == 'open' and not node.get('conditionalOn')
                and contract_digest(node) == CONTRACT_SHA256[action],
                'The reviewed application contract/status changed: ' + action)
        require(CONDITIONAL_PREMISE['node'] in node['needs'], 'Conditional producer must remain a direct input')
        require(audit['activeContracts'][action]['nodeSha256'] == action_digest(node),
                'Existing application source-review digest is stale: ' + action)
        matches = [item for item in catalogue['nodes'] if item['id'] == action]
        require(len(matches) == 1 and matches[0] == node, 'Active application and atomic catalogue differ')
        for path in FILES_BY_ACTION[action]:
            if path not in node['files']:
                node['files'].append(path)
        require(APPLICATION_TEXT[action] not in node['evidence'], 'Application evidence already present')
        # Preserve the exact earlier generic supporting text as clearly labelled history.
        node['evidence'] = APPLICATION_TEXT[action] + ' Earlier review history: ' + node['evidence']
        node['status'] = 'conditional'
        node['conditionalOn'] = [copy.deepcopy(CONDITIONAL_PREMISE)]
        for key in MUTABLE_NODE_FIELDS:
            matches[0][key] = copy.deepcopy(node[key])
        require(matches[0] == node, 'Proposed application and atomic catalogue differ')
        contract = audit['activeContracts'][action]
        require(SUPPORT_KEY not in contract['reviewBasis'], 'Application review basis already exists')
        contract['reviewBasis'].append(SUPPORT_KEY)
        for check in SOURCE_CHECKS[action]:
            path, declaration = check['path'], check['declaration']
            body = scoped_path(repo, path).read_text()
            lines = [index for index, line in enumerate(body.splitlines(), 1)
                     if re.match(r'^(?:public\s+)?theorem\s+' + re.escape(check['sourceName']) + r'\b', line)]
            require(len(lines) == 1, 'Expected one source declaration: ' + declaration)
            require(not any(item.get('path') == path and item.get('declaration') == declaration
                            for item in contract['sourceChecks']), 'Application source check already exists')
            contract['sourceChecks'].append({
                'path': path, 'declaration': declaration, 'line': lines[0],
                'sourceSha256': EXPECTED_SOURCES[path],
                'materialHypotheses': check['materialHypotheses'], 'role': check['role']})
        contract['nodeSha256'] = action_digest(node)
    for path, digest in EXPECTED_SOURCES.items():
        require(path not in audit['sourceSha256'] or audit['sourceSha256'][path] == digest,
                'An existing source-audit binding conflicts with this accepted source')
        audit['sourceSha256'][path] = digest
    counts = dict(Counter(item['status'] for item in milestones['nodes']))
    expected_counts = dict(counts_before)
    expected_counts['open'] -= 2
    expected_counts['conditional'] = expected_counts.get('conditional', 0) + 2
    require(counts == expected_counts, 'Status changes exceed the two reviewed conditional applications')
    audit['statusCounts'] = counts
    run = review['run_id']
    audit[SUPPORT_KEY] = {
        'date': '2026-12-06', 'actions': list(ACTIONS), 'proofSourceCommit': PROOF,
        'change': 'The exact coherent-family compact-escape and full-square-continuity applications are Conditional on the same supplied C. Statements, assumptions, needs, selected witnesses and all adjacent statuses are unchanged.',
        'conditionalOn': [copy.deepcopy(CONDITIONAL_PREMISE)],
        'verification': EVIDENCE_DOC, 'compilerEvidence': EVIDENCE_RECEIPT,
        'compilerRun': run, 'independentAcceptanceSha256': sha(independent_bytes),
        'artifactReviewSha256': sha(review_bytes), 'providerArchiveSha256': archive_hash,
        'statementReview': SOURCE_REVIEW_FILE, 'statementReviewSha256': SOURCE_REVIEW_SHA256,
        'verificationBoundary': 'Seven strict roots and forty-two owned parts; exhaustive actual-origin audit of six consumer modules and twenty-four public heads. The producer retains its upstream same-slice inverse premise; no adjacent nonstationarity/recovery, inverse, injectivity, fullness or collar action is promoted.',
    }
    require(milestones['meta'] == milestone_before['meta'], 'Unexpected milestone metadata change')
    require(len(milestones['nodes']) == len(milestone_before['nodes']), 'Active action count changed')
    for earlier, later in zip(milestone_before['nodes'], milestones['nodes']):
        if earlier['id'] not in ACTIONS:
            require(earlier == later, 'Another action record changed')
        else:
            require({k: v for k, v in earlier.items() if k not in MUTABLE_NODE_FIELDS} ==
                    {k: v for k, v in later.items() if k not in MUTABLE_NODE_FIELDS},
                    'An application mathematical contract, selected witness or needs changed')
            require(later['status'] == 'conditional'
                    and later['conditionalOn'] == [CONDITIONAL_PREMISE], 'Application condition differs from review')
    require({k: v for k, v in catalogue_before.items() if k != 'nodes'} ==
            {k: v for k, v in catalogue.items() if k != 'nodes'}, 'Unrelated atomic catalogue section changed')
    require(len(catalogue_before['nodes']) == len(catalogue['nodes']), 'Atomic catalogue count changed')
    for earlier, later in zip(catalogue_before['nodes'], catalogue['nodes']):
        if earlier['id'] not in ACTIONS:
            require(earlier == later, 'Another atomic catalogue record changed')
        else:
            require({k: v for k, v in earlier.items() if k not in MUTABLE_NODE_FIELDS} ==
                    {k: v for k, v in later.items() if k not in MUTABLE_NODE_FIELDS},
                    'An application catalogue contract or needs changed')
    for key in audit_before['activeContracts']:
        if key not in ACTIONS:
            require(audit_before['activeContracts'][key] == audit['activeContracts'][key], 'Another action audit changed')
    require(audit[FIRST_SUPPORT_KEY] == audit_before[FIRST_SUPPORT_KEY], 'First generic support record changed')
    doc = read(EVIDENCE_DOC).decode()
    marker = '## Validation boundary\n'
    require(doc.count(marker) == 1, 'Expected one documentation validation boundary')
    doc_prefix, _ = doc.split(marker)
    validation = (
        f'## Validation boundary\n\n'
        f'Immutable proof `{PROOF}` passed fresh strict validation of all seven owned roots '
        f'in [run {run}](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/{run}). '
        f'The provider-authenticated archive and all forty-two owned output parts passed '
        f'the frozen verifier `{VERIFIER}` and a separate independent final-artifact review.\n\n'
        f'The exhaustive six-origin audit checked {review["audit"]["declarations"]} actual '
        f'declarations, including {review["audit"]["private_declarations"]} private declarations, '
        f'and all twenty-four required exported heads: twenty theorems and four definitions. '
        f'Its recursive axiom closure is confined to `propext`, `Classical.choice` and `Quot.sound`.\n\n'
        f'The accepted closure contains {review["project_receipts"]} project receipts and '
        f'{review["external_inherited_cache_modules"]} pinned external cache modules. '
        f'Inherited exact-source dependencies are not described as freshly replayed proof kernels. '
        f'The current integration tree was compared with every imported project source and '
        f'the three build configuration files in the accepted archive. The first compact-escape '
        f'proof and its accepted supporting evidence remain unchanged.\n\n'
        f'The independently reviewed same-C statement match supports changing precisely '
        f'`{ACTIONS[0]}` and `{ACTIONS[1]}` from Open to Conditional on the same '
        f'`strip-gluing--trine-coherent-corrections` input. Their statements, assumptions and '
        f'needs are unchanged. The producer remains Conditional on its recorded same-slice '
        f'inverse premise, and all adjacent application statuses remain unchanged.\n\n'
        f'[Compiler receipt](native-trine-regional-continuity.json), '
        f'[exact artifact review](native-trine-regional-continuity/accepted-artifact-review.json), '
        f'[statement review](native-trine-regional-continuity/reviews/coherent-bridges-and-producer-domain-corrected.md), '
        f'and [independent acceptance](native-trine-regional-continuity/reviews/final-artifact-acceptance.md) '
        f'record this evidence. Validation-only PR #25 must be closed without merging.\n')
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
                     if paragraph.startswith('Active Codex local-S regional native-continuity lane')
                     and 'session `ecb52`' in paragraph and f'`{ACTIONS[1]}`' in paragraph]
    require(len(claim_indices) == 1, 'Expected the one active native-continuity claim to release')
    claim_index = claim_indices[0]
    paragraphs[claim_index] = (
        'Completed Codex local-S regional continuity and coherent-consumer lane (6 Dec, session '
        '`ecb52`, PR #26; claim RELEASED): the exact original full-square continuity and compact '
        'escape applications for the same supplied coherent C are accepted and recorded as '
        f'Conditional at `{ACTIONS[1]}` and `{ACTIONS[0]}`. Seven fresh strict roots at `{PROOF}`, '
        f'forty-two owned output parts, and the exhaustive six-origin/'
        f'{review["audit"]["declarations"]}-declaration/twenty-four-public-head audit '
        '(twenty theorems and four definitions) passed provider-bound and separate independent '
        'reviews. C.regionalZero and C.toRegionalFamily preserve the original packets, offsets, '
        'corrections, source gauges, branch geometry and neck; C.continuous_carried discharges '
        'the coordinate-continuity premise. Compact escape retains the supplied nonstationarity '
        'threshold and witnesses and only increases the common neck. The one explicit direct '
        'conditional input of both applications is that same coherent C. Its producer remains '
        'Conditional on the recorded same-slice inverse; adjacent recovery/nonstationarity, '
        'inverse, injectivity, fullness and collar statuses are unchanged. '
        '[Source and paper match](evidence/native-trine-regional-continuity.md) · '
        '[Accepted receipt](evidence/native-trine-regional-continuity.json). '
        'The separately accepted first compact-escape supporting packet is preserved.')
    # The separately reviewed first-stage coordination patch retains this claim
    # after releasing only the generic first proof. Release that exact claim now.
    escape_marker = 'PR #24; generic support RELEASED; same-family attachment CLAIMED in PR #26'
    escape_pending = (
        f'`{ACTIONS[0]}` remains Open pending strict acceptance of the literal same-C attachment in PR #26.')
    escape_active_note = (
        'Active PR #26 attachment: `NativeTrineCoherentEscape.lean` applies the actual '
        '`TrineCoherentCorrectionFamily` through its literal regional projection. '
        'This continuing claim covers compact escape only; the adjacent coherent '
        'nonstationarity action remains outside this claim. No second-epoch compiler '
        'acceptance is claimed in this first-proof release record.')
    escape_indices = [i for i, paragraph in enumerate(paragraphs)
                      if paragraph.startswith('Completed Codex local-S regional compact-escape lane')
                      and 'session `ecb52`' in paragraph and escape_marker in paragraph
                      and FIRST_PROOF in paragraph and f'`{ACTIONS[0]}`' in paragraph]
    require(len(escape_indices) == 1 and escape_indices[0] != claim_index,
            'First record must preserve the active PR26 coherent-escape claim before its final release')
    escape_index = escape_indices[0]
    escape_before = paragraphs[escape_index]
    require(escape_before.count(escape_pending) == 1 and escape_before.count(escape_active_note) == 1,
            'The reviewed continuing escape-claim wording differs')
    paragraphs[escape_index] = escape_before.replace(
        escape_marker,
        'PR #24; generic support RELEASED; same-family attachment completed in PR #26; claim RELEASED').replace(
        escape_pending,
        f'`{ACTIONS[0]}` is now Conditional on the same coherent-corrections producer after independent '
        'acceptance of its literal same-C attachment in PR #26.').replace(
        escape_active_note,
        f'The PR #26 attachment at `{PROOF}` is independently accepted: '
        '`NativeTrineCoherentEscape.lean` applies the actual same C and preserves the supplied '
        'nonstationarity threshold and witnesses. The adjacent coherent nonstationarity action '
        'and every other lane remain outside this status update. The first generic compiler '
        'acceptance and all of its evidence bytes are unchanged.')
    coordination_after = '\n\n'.join(paragraphs).encode()
    remaining_before = coordination.split('\n\n')
    remaining_after = coordination_after.decode().split('\n\n')
    for own_index in sorted((claim_index, escape_index), reverse=True):
        remaining_before.pop(own_index)
        remaining_after.pop(own_index)
    require(remaining_before == remaining_after, 'Another coordination claim changed')
    # Preserve the attestation bytes exactly; the receipt names its durable report copy.
    receipt = {
        'schema': 'native-trine-coherent-consumer-applications/v1', 'date': '2026-12-06',
        'status': 'strict-compiler-and-independent-artifact-review-passed',
        'proofSourceCommit': PROOF, 'applicationActions': list(ACTIONS),
        'blueprintStatusChanges': [{'id': action, 'from': 'open', 'to': 'conditional',
                                   'conditionalOn': [copy.deepcopy(CONDITIONAL_PREMISE)]} for action in ACTIONS],
        'statementReview': SOURCE_REVIEW_FILE, 'statementReviewSha256': SOURCE_REVIEW_SHA256,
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
        'scope': 'The same supplied coherent C has continuous literal full-square physical maps and compact-escaping original native quotient classes. The exact two applications are Conditional on that same coherent-corrections producer, whose upstream same-slice inverse premise remains. First generic evidence, all other action statuses and all graph contracts are preserved; no unconditional producer, inverse, injectivity, fullness or collar conclusion is claimed.',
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
                              (REPORT_COPY, report_bytes), (SOURCE_REVIEW_FILE, source_review_bytes),
                              (EVIDENCE_DIR + '/verify_candidate.py', verifier_path.read_bytes())):
        key = relative.removeprefix('blueprint/')
        audit['reviewFiles'][key] = sha(content)
    allowed_audit_keys = {'activeContracts', 'sourceSha256', 'reviewFiles', 'statusCounts', SUPPORT_KEY}
    require({k: v for k, v in audit_before.items() if k not in allowed_audit_keys} ==
            {k: v for k, v in audit.items() if k not in allowed_audit_keys}, 'Unrelated source-audit section changed')
    writes[CORE_METADATA[1]] = json_bytes(audit)
    for relative in writes:
        path = scoped_path(repo, relative)
        originals.setdefault(relative, path.read_bytes() if path.exists() else None)
        if relative not in CORE_METADATA and relative != EVIDENCE_DOC and path.exists():
            require(originals[relative] == writes[relative], 'Refusing to overwrite different prior evidence: ' + relative)
    guard_before = {relative: read(relative) for relative in (*FROZEN, *BUILD_INPUTS)}
    guard_before.update(first_preserved)
    guard_before[SOURCE_REVIEW_FILE] = source_review_bytes
    for relative in GENERATED:
        read(relative)
    plan = {
        'scope': 'Exactly two reviewed same-C applications become Conditional; first generic proof and all other actions remain unchanged.',
        'proofSourceCommit': PROOF, 'integrationHead': original_head,
        'expectedMain': args.expected_main, 'actions': list(ACTIONS), 'statusBefore': 'open', 'statusAfter': 'conditional',
        'unchangedContractSha256': CONTRACT_SHA256,
        'nodeFieldsChanged': sorted(MUTABLE_NODE_FIELDS),
        'sourceChecksAdded': {action: len(checks) for action, checks in SOURCE_CHECKS.items()},
        'matchingAtomicCatalogueFieldsChanged': sorted(MUTABLE_NODE_FIELDS),
        'reviewBasisAdded': SUPPORT_KEY, 'countsBefore': counts_before, 'countsAfter': counts,
        'conditionalOn': [CONDITIONAL_PREMISE], 'producerStatusUnchanged': producer['status'],
        'READMECurrentCounts': replacement, 'historicalREADMEParagraphsChanged': False,
        'otherCoordinationClaimsChanged': False, 'importedProjectFilesRechecked': len(source_bindings) - 3,
        'releasedCoordinationClaims': list(ACTIONS),
        'writes': {relative: {'beforeSha256': sha(originals[relative]) if originals[relative] is not None else None,
                             'afterSha256': sha(content)} for relative, content in writes.items()},
        'rebuild': [sys.executable, 'blueprint/build.py'],
        'noRelayout': True, 'earlierCompactEscapeAcceptanceChanged': False,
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
    print('Applied two accepted Conditional applications and rebuilt the actual frozen blueprint; no commit or publication performed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean'))
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--artifact-review', type=Path, required=True)
    parser.add_argument('--independent-review', type=Path, required=True)
    parser.add_argument('--expected-main', required=True)
    parser.add_argument('--apply', action='store_true')
    main(parser.parse_args())
