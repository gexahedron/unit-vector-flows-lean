#!/usr/bin/env python3
"""Gated, latest-main integration of exactly two accepted coherent consumers.

Default: validate all evidence/current-tree guards and print a proposed patch
summary without changing the repository. --apply performs only the listed
metadata/evidence writes, then invokes the ordinary frozen blueprint rebuild.
This program never fetches, commits, pushes, merges, or changes a Lean source.

Required independent-review JSON:
  schema: native-trine-regional-continuity-independent-acceptance/v6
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

PROOF = '3ef4622c4de235583424cc1261a04d03568de9b0'
VERIFIER = '7ea5b087a9bf75eb10d8cb1c28a017079886ce41662d195fca84f1e4dbe4b02c'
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
 'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean': '3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean': 'af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4',
 'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean': 'd3c436a7f9763d05494650cded754c3ce27f3949ce204738b75dabd23385443d',
 'JainFirst/Pairwise/NativeTrineCoherentEscape.lean': 'ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337',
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
SOURCE_REVIEW_FILE = EVIDENCE_DIR + '/reviews/coherent-bridges-and-producer-upstream-discharged.md'
SOURCE_REVIEW_SHA256 = 'f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a'
CONTRACT_SHA256 = {'collar-coverage--trine-coherent-compact-escape': '717925e72e90bc1662c8268ed6736cbd8708368a7b964c4e1c46a6069666647c',
 'gluing-smoothness--trine-coherent-native-continuity': '34bdcbd0fc66fd4447174405a939097591fd6068688b2d79c9bcab35f364dbb4'}
PRODUCER = 'strip-gluing--trine-coherent-corrections'
UPSTREAM_REVIEW_MAIN = 'a63a1656b65bd754011bd2a0a3ea85f9a35d57de'
REMAINING_PREMISES = {'collar-coverage--trine-coherent-compact-escape': {'node': 'strip-gluing--trine-coherent-nonstationarity',
                                                    'hypothesis': 'The common nonstationarity threshold and '
                                                                  'pointwise nonstationarity witnesses for '
                                                                  'the native recoveries of the same '
                                                                  'once-selected coherent family C, as '
                                                                  'specified by '
                                                                  'strip-gluing--trine-coherent-nonstationarity. '
                                                                  'Compact escape starts beyond that '
                                                                  'supplied threshold and retains its exact '
                                                                  'witnesses, original datum, packets, '
                                                                  'zeros, weight, full chord pairs and '
                                                                  'native quotient.'},
 'gluing-smoothness--trine-coherent-native-continuity': {'node': 'strip-gluing--trine-coherent-smooth-recovery',
                                                         'hypothesis': 'The smooth native recoveries of the '
                                                                       'same once-selected coherent family '
                                                                       'C, supplied by '
                                                                       'strip-gluing--trine-coherent-smooth-recovery, '
                                                                       'have their entire '
                                                                       'compactified-square maps equal to '
                                                                       "C's literal restored-offset physical "
                                                                       'maps. The original packets, '
                                                                       'corrections, offsets, full chord '
                                                                       'endpoints, weight and ray are '
                                                                       'retained; no recovery with a '
                                                                       'different physical map is '
                                                                       'substituted.'}}
PREREQUISITE_CONTRACT_SHA256 = {'gluing-convergence--closed-window-c0': '1960574247ee934967772697abde0cdbe537e1712df808b429a147db52b7ef9b',
 'gluing-smoothness--trine-spliced-source-identifications': 'baa0e85bbb79aee68d8223e232bc9bfd4247c38877141f47a4ead9fdf41f22bf',
 'strip-gluing--trine-coherent-corrections': '92481a883a69dc24c93a563ad72cd51703ae6be52dacbbc12d918cdc5cd6be72',
 'strip-gluing--trine-coherent-nonstationarity': 'c00de524a554690b39ab0d83c68673be1858e0f2afb9226dfbf9bf7d7c69a755',
 'strip-gluing--trine-coherent-smooth-recovery': '82eee8949c51f6f1d69b39decde822f10d2b6337d319e7e2bdb94c4dae5f44df',
 'varying-vertex-data--selected-whole-fibres': '7516b36d32fd51386973bda1099e491fa8aab86314edef577d8925873ba9d57f'}
# Source identity only: these separately accepted upstream files are not fresh consumer checks.
UPSTREAM_SOURCE_HASHES = {'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseAudit.lean': 'ed0ee638e06688c9ff3176874687b6066e25ebbce331233c35be13de219f4219',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseCoherentAdapter.lean': 'ab36025eb5a7da16e0b5b2722bb2c6910a8fc404f984391e47c8b25c192e1155',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseDirectionalIndex.lean': '4f646297f7a36dfd4dba8bb20264f4ed4957f64aaed74bf7fe8f2560d7a60f3e',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseDirectionalOrbit.lean': '5d58fb3c060c08f4ac507f03e64ac670c8885cea218a97792f98a1d66f9591ac',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseFinite.lean': 'ece29b10110e7028008f570c0f2760312b93eb7f7fda69665b7ded1951472b1a',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseFredholmPatch.lean': 'f9180fcfde8f2034a740e6f6216977985edb8a525ea4adac8939396adea64bcb',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseIntegratedResponse.lean': 'e4662466e1355b017b6488c2928721b8eee0dfcabcfc43d7a1910f5b7db6a93c',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseKernelCut.lean': '3248cd018821130126067dd0bed7d422f850c614edbe24259e52522666023292',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseMiddleWitness.lean': '206e8c95cf263892c273ffd9b28da72489578dbfafd8603993ee14c69352ffe3',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseOriginalSelector.lean': '6df8cf2e6bee7b0a539357ddc5b0437f1b86152a477c3f231e8374a1c982b7d9',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePatchedProbe.lean': 'f983310bbd833221bb1dc9696b3309afdd56e8c47553a59fbaf2ba3fd39ac5a7',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhaseBound.lean': 'a4cdaec2368b324980ab57a384f548ad11c8510b9c101ec377a7b8f27f57f175',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalAssembly.lean': '5f9b3a0f66e3c4ead4264b82b162870a418e21a36dfb71842beb08e8a57afb93',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalColumnAlgebra.lean': 'f0c09d6b48919c75925ef2cf3acd8c6ddfe6dbd439c488a11d5e628456a9bada',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual.lean': '24c3a8b8faaa7f7bf3ee0baef44abc2465aff98b868ecc9a097aeb745c3a3c60',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalColumns.lean': '552f181c74391abfedc417839d8ae2ec81dce22363e5bc14fad396d73bb905e5',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalCompare.lean': '95d7abcc65f12d2735dc6f9768c2400c390f98cdb05471d7b2cd7da19f7928e9',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalKernel.lean': '42951c77a96fd685f4f233dd90ed287ceb39db7a159943436a3baa71508c265c',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInversePhysicalPatch.lean': '21748b267db7aea3d059229064736dc1be1fd6e943ed83ff40c13996074ee84c',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseQuantitativeSplit.lean': '93f3a74105eb73514c8e6b8b100c644c8e66da328c798cd521a893721ea4b22f',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow.lean': 'd26f22907736a545e8dbf72e7f6586d776534cace43a2958ae6555643d1bf74b',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseReverseDefect.lean': '1227282f23aef33bb5eecc544f2f43e2fcc133068e0ff63011e616ad01a8e78d',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSelected.lean': '294019bd55c9cbe6db00689bd3fb75d7ba802521f528f514ee27de76c12e551d',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSlicedAlgebra.lean': 'b513a38b2381742a8dce5b5d9cecb0840aea7965fde4692d1005579ed0eb5300',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSlopeCut.lean': '8cfb50ed83e0a76f0c0f59f34948116787cd26a7cbdb092bbd09c35c74be230a',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSlopeGap.lean': '05f304eb48c797e8824ce7bb70015eea96cc1308816fce8f99921490068eff86',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSlopePath.lean': '0b0605534efe1e5ceeab82ef77fba3bd7e3554227d6ea8b3d7562bce107f3a0f',
 'JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseTargetCutoff.lean': '4830eb5da5b6b93cbfd22a1ac023130cb3607afc8f60068546304964737b33fa'}
FILES_BY_ACTION = {'collar-coverage--trine-coherent-compact-escape': ['JainFirst/Pairwise/NativeTrineCoherentEscape.lean',
                                                    'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean'],
 'gluing-smoothness--trine-coherent-native-continuity': ['JainFirst/Pairwise/NativeTrineRegionalContinuityTube.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuity.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityFamily.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityLocal.lean',
                                                         'JainFirst/Pairwise/NativeTrineCoherentContinuity.lean',
                                                         'JainFirst/Pairwise/NativeTrineRegionalContinuityAudit.lean']}
APPLICATION_TEXT = {'collar-coverage--trine-coherent-compact-escape': 'Accepted literal coherent-family application, 6 Dec '
                                                   '2026: the bridge applies the regional compact-escape '
                                                   'theorem to C.toRegionalFamily, whose packet, offset, '
                                                   'correction, branch geometry and neck are the original '
                                                   'selected ones by definitional equality. For the same '
                                                   'OriginalLocalPacket, original positive weight and rate, '
                                                   'every member of the complete broken-pair carrier and '
                                                   'arbitrary compact sets in the original full-chord native '
                                                   'quotients are covered. The theorem preserves the '
                                                   'supplied nonstationarity threshold and witnesses and '
                                                   'only takes a later common neck. A companion derives a '
                                                   'common nonstationarity threshold from C and the original '
                                                   "packet without changing that adjacent action's status. "
                                                   'No comparison with the old inverse bound or new family '
                                                   'selection is required. The same coherent producer and '
                                                   'its sliced inverse are already Proved on main. This '
                                                   'consumer proof does not claim injectivity, fullness, '
                                                   'properness or a collar. Exact source, statement review '
                                                   'and compiler evidence: '
                                                   'evidence/native-trine-regional-continuity.md and '
                                                   'evidence/native-trine-regional-continuity.json.',
 'gluing-smoothness--trine-coherent-native-continuity': 'Accepted literal coherent-family application, 6 Dec '
                                                        '2026: the bridge obtains the required fixed-source '
                                                        'coordinate continuity directly from '
                                                        'C.continuous_carried by the original continuous '
                                                        'subtype inclusion. It applies the regional '
                                                        'full-square consumer to C.regionalZero, retaining '
                                                        'the exact original packet, offset and selected '
                                                        'correction, and proves continuity of the literal '
                                                        '(originalPacket ...).tube.map (C.correction ...) on '
                                                        'the entire compactified square. The same native '
                                                        'recoveries are continuous, and their original '
                                                        'quotient classes are continuous under supplied '
                                                        'nonstationarity witnesses. The tube theorem retains '
                                                        'its entire original radius; the generic local '
                                                        'consumer also allows smaller actual open coordinate '
                                                        'neighborhoods. No new coordinate-continuity, '
                                                        'smooth-recovery, PDE or inverse-estimate premise is '
                                                        'added by the intrinsic bridge. The same coherent '
                                                        'producer and its sliced inverse are already Proved '
                                                        'on main. Exact source, statement review and '
                                                        'compiler evidence: '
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
    # Only the reviewed status/evidence/file fields may advance between main pins.
    ignored = MUTABLE_NODE_FIELDS
    return sha(json.dumps({key: value for key, value in node.items() if key not in ignored},
                          ensure_ascii=False, sort_keys=True).encode())


def resolve_application_updates(current_nodes, main_nodes):
    """Use only the two reviewed adjacent-input cases at the exact main snapshot."""
    require({dep for action in ACTIONS for dep in current_nodes[action]['needs']} ==
            set(PREREQUISITE_CONTRACT_SHA256), 'The reviewed direct-input inventory changed')
    for action in ACTIONS:
        require(current_nodes[action] == main_nodes.get(action),
                'Application record differs from explicitly pinned main: ' + action)
    for dependency, digest in PREREQUISITE_CONTRACT_SHA256.items():
        require(dependency in current_nodes and current_nodes[dependency] == main_nodes.get(dependency),
                'Prerequisite record differs from explicitly pinned main: ' + dependency)
        require(contract_digest(current_nodes[dependency]) == digest,
                'A reviewed prerequisite contract/edge/witness changed: ' + dependency)
    producer = current_nodes[PRODUCER]
    require(producer['status'] == 'proved' and not producer.get('conditionalOn'),
            'The same coherent producer must remain Proved without a conditional premise')
    updates = {}
    for action in ACTIONS:
        node = current_nodes[action]
        clause = REMAINING_PREMISES[action]
        adjacent = clause['node']
        require(PRODUCER in node['needs'] and adjacent in node['needs'],
                'The producer and designated adjacent input must remain direct needs')
        statuses = {dependency: current_nodes[dependency]['status'] for dependency in node['needs']}
        for dependency, status in statuses.items():
            if dependency != adjacent:
                require(status == 'proved' and not current_nodes[dependency].get('conditionalOn'),
                        'An input other than the reviewed adjacent action is unfinished: ' + dependency)
        status = statuses[adjacent]
        if status == 'proved':
            require(not current_nodes[adjacent].get('conditionalOn'),
                    'A Proved adjacent input still carries a conditional premise')
            updates[action] = {'status': 'proved', 'prerequisiteStatuses': statuses}
        elif status in ('open', 'conditional'):
            updates[action] = {'status': 'conditional', 'conditionalOn': [copy.deepcopy(clause)],
                               'prerequisiteStatuses': statuses}
        else:
            raise ValueError('Unsupported adjacent-input status for ' + action + ': ' + str(status))
    return updates


def application_status_description(action, update):
    if update['status'] == 'proved':
        return f'`{action}` is Formalized because every existing direct prerequisite is Proved'
    return (f'`{action}` is Conditional only on '
            f'`{update["conditionalOn"][0]["node"]}`')


def application_status_change(action, update):
    change = {'id': action, 'from': 'open', 'to': update['status']}
    if update['status'] == 'conditional':
        change['conditionalOn'] = copy.deepcopy(update['conditionalOn'])
    return change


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
    require(subprocess.run(['git', '-C', str(repo), 'merge-base', '--is-ancestor',
                            UPSTREAM_REVIEW_MAIN, args.expected_main], capture_output=True).returncode == 0,
            'The pinned latest main must include the reviewed upstream discharge')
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
    require(independent['schema'] == 'native-trine-regional-continuity-independent-acceptance/v6'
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
        for path, digest in UPSTREAM_SOURCE_HASHES.items():
            require(sha(git('show', UPSTREAM_REVIEW_MAIN + ':' + path)) == digest
                    and sha(git('show', args.expected_main + ':' + path)) == digest
                    and sha(scoped_path(repo, path).read_bytes()) == digest,
                    'A separately reviewed upstream source identity changed: ' + path)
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
    require(SUPPORT_KEY not in audit, 'These accepted applications are already integrated')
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
    main_metadata = json_read(git('show', args.expected_main + ':blueprint/milestones.json'))
    main_nodes = {item['id']: item for item in main_metadata['nodes']}
    require(len(main_nodes) == len(main_metadata['nodes']), 'Duplicate action in pinned main')
    updates = resolve_application_updates(current_nodes, main_nodes)
    producer = current_nodes[PRODUCER]
    status_changes = [application_status_change(action, updates[action]) for action in ACTIONS]
    status_summary = '; '.join(application_status_description(action, updates[action]) for action in ACTIONS)
    for dependency in PREREQUISITE_CONTRACT_SHA256:
        require(audit['activeContracts'][dependency]['nodeSha256'] == action_digest(current_nodes[dependency]),
                'A prerequisite source-audit digest is stale: ' + dependency)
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
        require(PRODUCER in node['needs'], 'The Proved coherent producer must remain a direct input')
        require(audit['activeContracts'][action]['nodeSha256'] == action_digest(node),
                'Existing application source-review digest is stale: ' + action)
        matches = [item for item in catalogue['nodes'] if item['id'] == action]
        require(len(matches) == 1 and matches[0] == node, 'Active application and atomic catalogue differ')
        for path in FILES_BY_ACTION[action]:
            if path not in node['files']:
                node['files'].append(path)
        require(APPLICATION_TEXT[action] not in node['evidence'], 'Application evidence already present')
        update = updates[action]
        decision = (application_status_description(action, update) + ' at latest-main pin ' +
                    args.expected_main + '. Existing needs and every adjacent action are unchanged. ' +
                    ('The clause records the separately owned application input, not a new analytic premise.'
                     if update['status'] == 'conditional' else 'No conditionalOn field is retained.'))
        # Preserve the exact earlier generic supporting text as clearly labelled history.
        node['evidence'] = APPLICATION_TEXT[action] + ' ' + decision + ' Earlier review history: ' + node['evidence']
        node['status'] = update['status']
        if update['status'] == 'conditional':
            node['conditionalOn'] = copy.deepcopy(update['conditionalOn'])
        else:
            node.pop('conditionalOn', None)
        for key in MUTABLE_NODE_FIELDS:
            if key in node:
                matches[0][key] = copy.deepcopy(node[key])
            else:
                matches[0].pop(key, None)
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
    expected_counter = Counter(counts_before)
    expected_counter['open'] -= len(ACTIONS)
    for update in updates.values():
        expected_counter[update['status']] += 1
    require(all(value >= 0 for value in expected_counter.values()), 'Negative expected action count')
    expected_counts = {key: value for key, value in expected_counter.items() if value}
    require(counts == expected_counts, 'Status changes exceed the two reviewed application decisions')
    audit['statusCounts'] = counts
    run = review['run_id']
    audit[SUPPORT_KEY] = {
        'date': '2026-12-06', 'actions': list(ACTIONS), 'proofSourceCommit': PROOF,
        'change': 'The exact same-C applications receive only the reviewed latest-main status decisions. Statements, assumptions, needs, selected witnesses and all adjacent statuses are unchanged.',
        'blueprintStatusChanges': copy.deepcopy(status_changes),
        'prerequisiteStatusesAtMain': {action: updates[action]['prerequisiteStatuses'] for action in ACTIONS},
        'integrationBaseMain': args.expected_main,
        'verification': EVIDENCE_DOC, 'compilerEvidence': EVIDENCE_RECEIPT,
        'compilerRun': run, 'independentAcceptanceSha256': sha(independent_bytes),
        'artifactReviewSha256': sha(review_bytes), 'providerArchiveSha256': archive_hash,
        'statementReview': SOURCE_REVIEW_FILE, 'statementReviewSha256': SOURCE_REVIEW_SHA256,
        'verificationBoundary': 'Seven strict roots and forty-two owned parts; exhaustive actual-origin audit of six consumer modules and twenty-four public heads. Main already proves the same sliced inverse and coherent C. Conditional clauses, if present, name only the reviewed unfinished adjacent input; all direct inputs Proved gives Proved without conditionalOn. No adjacent action is changed or freshly certified by this consumer artifact.',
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
            update = updates[earlier['id']]
            require(later['status'] == update['status'], 'Application status differs from reviewed decision')
            if update['status'] == 'conditional':
                require(later.get('conditionalOn') == update['conditionalOn'],
                        'Application condition differs from its exact adjacent-input clause')
            else:
                require('conditionalOn' not in later, 'A Proved application retains conditionalOn')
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
        f'At explicitly checked latest-main pin `{args.expected_main}`, {status_summary}. '
        f'Only these two previously Open records change. Their statements, assumptions, needs '
        f'and selected witnesses are unchanged. The same coherent producer is already Proved; '
        f'any remaining Conditional clause names only the exact separately owned adjacent '
        f'application. All adjacent records remain unchanged. The actual decisions are recorded '
        f'in the integration receipt.\n\n'
        f'[Compiler receipt](native-trine-regional-continuity.json), '
        f'[exact artifact review](native-trine-regional-continuity/accepted-artifact-review.json), '
        f'[statement review](native-trine-regional-continuity/reviews/coherent-bridges-and-producer-upstream-discharged.md), '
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
        'escape applications for the same supplied coherent C are accepted. '
        f'At latest-main pin `{args.expected_main}`, {status_summary}. Seven fresh strict roots at `{PROOF}`, '
        f'forty-two owned output parts, and the exhaustive six-origin/'
        f'{review["audit"]["declarations"]}-declaration/twenty-four-public-head audit '
        '(twenty theorems and four definitions) passed provider-bound and separate independent '
        'reviews. C.regionalZero and C.toRegionalFamily preserve the original packets, offsets, '
        'corrections, source gauges, branch geometry and neck; C.continuous_carried discharges '
        'the coordinate-continuity premise. Compact escape retains the supplied nonstationarity '
        'threshold and witnesses and only increases the common neck. The same sliced inverse '
        'and coherent C are already Proved on main. Any recorded Conditional clause concerns '
        'only the exact unfinished adjacent application; all direct inputs Proved gives Formalized '
        'without conditionalOn. Adjacent recovery/nonstationarity, inverse, injectivity, fullness '
        'and collar records are unchanged. '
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
        application_status_description(ACTIONS[0], updates[ACTIONS[0]]) +
        f' at latest-main pin `{args.expected_main}`, after independent acceptance of its literal '
        'same-C attachment in PR #26.').replace(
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
        'schema': 'native-trine-coherent-consumer-applications/v2', 'date': '2026-12-06',
        'status': 'strict-compiler-and-independent-artifact-review-passed',
        'proofSourceCommit': PROOF, 'applicationActions': list(ACTIONS),
        'blueprintStatusChanges': copy.deepcopy(status_changes),
        'prerequisiteStatusesAtMain': {action: updates[action]['prerequisiteStatuses'] for action in ACTIONS},
        'prerequisiteContractSha256': PREREQUISITE_CONTRACT_SHA256,
        'upstreamSourceGuard': {'reviewedMain': UPSTREAM_REVIEW_MAIN,
                                'sourceSha256': UPSTREAM_SOURCE_HASHES, 'freshConsumerChecks': False},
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
        'scope': 'The same supplied coherent C has continuous literal full-square physical maps and compact-escaping original native quotient classes. Main already supplies the sliced inverse and coherent C. This receipt records the exact two status decisions at its explicit latest-main pin: only the reviewed remaining adjacent clause when unfinished, or Proved without conditionalOn when all direct inputs are Proved. First generic evidence, all other actions and all graph contracts are preserved. The consumer artifact does not freshly certify the separately published upstream proof or any adjacent, injectivity, fullness or collar action.',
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
        'scope': 'Exactly two reviewed same-C applications receive the allowed latest-main status decisions; first generic proof and all other actions remain unchanged.',
        'proofSourceCommit': PROOF, 'integrationHead': original_head,
        'expectedMain': args.expected_main, 'actions': list(ACTIONS), 'statusBefore': 'open',
        'blueprintStatusChanges': copy.deepcopy(status_changes),
        'statusAfter': {action: updates[action]['status'] for action in ACTIONS},
        'unchangedContractSha256': CONTRACT_SHA256,
        'nodeFieldsChanged': sorted(MUTABLE_NODE_FIELDS),
        'sourceChecksAdded': {action: len(checks) for action, checks in SOURCE_CHECKS.items()},
        'matchingAtomicCatalogueFieldsChanged': sorted(MUTABLE_NODE_FIELDS),
        'reviewBasisAdded': SUPPORT_KEY, 'countsBefore': counts_before, 'countsAfter': counts,
        'conditionalOnByAction': {action: updates[action]['conditionalOn'] for action in ACTIONS
                                  if updates[action]['status'] == 'conditional'},
        'prerequisiteStatusesAtMain': {action: updates[action]['prerequisiteStatuses'] for action in ACTIONS},
        'prerequisiteContractSha256': PREREQUISITE_CONTRACT_SHA256,
        'upstreamSourceFilesRechecked': len(UPSTREAM_SOURCE_HASHES),
        'producerStatusUnchanged': producer['status'],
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
        require(git('rev-parse', 'refs/remotes/origin/main').decode().strip() == args.expected_main,
                'Explicit latest-main pin changed after planning')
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
        require(git('rev-parse', 'refs/remotes/origin/main').decode().strip() == args.expected_main,
                'Explicit latest-main pin changed during rebuild')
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
    print('Applied exactly two accepted latest-main application decisions and rebuilt the actual frozen blueprint; no commit or publication performed.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path('/workspace/scratch/ecb52ac89d85/unit-vector-flows-lean'))
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--artifact-review', type=Path, required=True)
    parser.add_argument('--independent-review', type=Path, required=True)
    parser.add_argument('--expected-main', required=True)
    parser.add_argument('--apply', action='store_true')
    main(parser.parse_args())
