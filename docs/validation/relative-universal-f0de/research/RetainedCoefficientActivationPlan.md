# Retained coefficient consumer: bounded activation plan

This is a read-only activation plan. The reviewed research source and contract
remain byte-stable and inactive. No implementation import, contribution root,
Audit entry, controller or cache policy has been changed by this work.

The source comparison uses lane commit
`e2c23144d23dd34e75f93b6c5f75c4bc16141ac6` and merged PR173 commit
`d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` (final PR source
`b9cd2770ab2b6aaa0ac107a113eb9b21ccc2a14c`). All common `JainFirst` source
blobs, the toolchain, Lake configuration/lock and common strict helper are
identical between those trees. The current research checkpoint is
`fb32eb587366c3e95aab92b2af6734a44d8e9b49`.

## Proposed permanent source and public heads

The permanent module is
`JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients`,
at `JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean`.
Copy the reviewed research source only after the existing six implementation
origins and Audit have passed and received independent acceptance. Drop the
`.Research` namespace suffix and update its inactive-status documentation;
preserve the hypotheses, one reference construction, one coefficient
construction, literal section definition, and same-section implication.

All four required exported heads have prefix
`JainFirst.Pairwise.NativeRelativeContinuationUniversal.`:

| Exact suffix | Audit `ConstantInfo` kind |
| --- | --- |
| `RetainedMovingCoefficientPacket` | `inductive` |
| `RetainedMovingCoefficientPacket.sectionMap` | `definition` |
| `RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm` | `theorem` |
| `exists_retained_coefficientPacket_native_and_conditionalOnto` | `theorem` |

The record itself is an inductive declaration; its generated `.mk` has kind
`constructor`. Do not classify the record head as a definition or constructor.

## Manifest and Audit deltas

Append the permanent module to the `roots` array in
`ci/lean/contributions/relative-universal-onto-20261210-f0de.json`. Keep its action
and single Audit root unchanged. No PR173 module becomes an owned implementation
origin; consume the merged supplier sources.

The Audit needs one direct `public import` and one direct `import all` for the
new permanent module, one origin entry containing the four heads above, and
exact-count guards changed from six to seven origins and from twenty to
twenty-four required heads. Preserve exhaustive actual-origin enumeration,
including generated/private declarations, declaration-kind checks, full kernel
types for required heads, and recursive axiom whitelist checks.

Two supplemental payloads are mandatory: the full kernel type of
`RetainedMovingCoefficientPacket.mk` and the complete elaborated definition body
of `RetainedMovingCoefficientPacket.sectionMap`. The record head's own type
only lists parameters and codomain; it does not expose the field contract.
Check each payload's actual owner, public visibility, declaration kind and
closed expression, reject duplicate payloads, and emit universe parameters.
The definition body must belong to an already checked required public head.
Enforce exactly one supplemental type and one definition body and record both
counts in the summary. These payloads supplement, rather than replace, the
twenty-four public-head types and the exhaustive recursive-axiom scan.
Source and compiled-expression review must check the same `C`, `G`, `F`,
weight, domain, radius and native readbacks throughout. The exact inactive
implementation and independent review are saved as
`AuditRetainedCoefficientsCandidate.lean` and
`AuditRetainedCoefficientsCandidate.referee.md`.

## Exact dependency delta

The import grammar and reverse-dependent freshness rule are those of the
unchanged `tools/lean/relative_universal_validate_f0de.py`. This is a graph and
receipt calculation, not a compiler run.

| Configuration | Project closure | Fresh checks | Inherited modules |
| --- | ---: | ---: | ---: |
| Existing six origins plus Audit | 1,515 | 33 | 1,482 |
| Retained selected-reference consumer | 2,482 | 45 | 2,437 |
| Hypothetical generic-coefficient-only consumer | 1,528 | 39 | 1,489 |

The existing saved hosted plan independently confirms the thirty-three current
fresh checks. The older local run's sixty-nine figure belongs to a different
local validation state and is not the count for this hosted baseline.

The selected consumer adds 967 project modules: one new owned module, eight
PR173 implementation modules, and 958 older transitive modules. Of the 958,
955 already appear in the accepted universal baseline and every source SHA256
matches exactly. The remaining three are absent from that baseline. The actual
fresh delta is therefore twelve modules, not 967. Forty-five remains below the
unchanged guard of eighty.

The eight newly consumed PR173 source paths are:

1. `JainFirst/Pairwise/NativeRelativeContinuationSectionJointReadout.lean`
2. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingCoefficients.lean`
3. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingEndJets.lean`
4. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingNormalize.lean`
5. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReference.lean`
6. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceGeometry.lean`
7. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceSelected.lean`
8. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReferenceTransport.lean`

The three older source paths newly requiring fresh checks under the existing
universal baseline are:

1. `JainFirst/Pairwise/NativeRelativeContinuationSectionCompactCoefficients.lean`
2. `JainFirst/Pairwise/NativeRelativeContinuationSectionCompactReadout.lean`
3. `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingReadout.lean`

The consumer does not import PR173's `MovingZero`, `MovingAttachment`, or
`MovingSelectedAttachment` modules. It reuses their lower suppliers without
reproducing their chart or atlas producers.

## Exact inherited-cohort consistency

The unchanged controller's `original_receipt` and `cohort_requirements` functions
were run as pure metadata checks for all 2,437 prospective inherited modules.
They passed, requiring 14,622 project artifact parts and 6,318 external artifact
parts. There were no conflicting project cross-import or external-output
hashes. All 2,437 project source hashes and the three configuration hashes match
the prospective source tree. The original receipts have stable successful
compiler runs, complete six-part outputs, matching before/after inputs and
original log hashes. Five original receipts are strict and 2,432 are ordinary;
these are dependency acceleration, not fresh owned-root acceptance.

The PR173 cohort map is bound by raw SHA256
`95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c`.
All 955 added inherited modules match that map on source hash, original receipt
hash and all six artifact hashes. For the full prospective inherited cohort,
2,431 modules match; the six absent from the PR173 map are existing universal
modules already covered by this lane's baseline. Every one of the 1,053 direct
external source hashes and all 6,318 external artifact hashes match the PR173
map as well. The eight PR173 implementation source hashes equal their accepted
checkpoint source hashes.

No new provider or controller is needed at the metadata-planning level. The
existing controller still has to restore its pinned project and universal
archives, match the actual selected output bytes, qualify every compiler,
source, configuration and import input, and freshly compile all forty-five
planned modules. This note has not restored or newly qualified any binary
outputs and grants no compiler or mathematical acceptance.

| Identity | SHA256 / revision |
| --- | --- |
| Lean v4.36.0 binary | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Common strict helper | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| Unchanged scoped controller | `d7ce3092d7580901b927eaa5c920bacbbb1518857af3a5b21579c0fa3581eaa1` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| Mathlib revision | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti revision | `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` |

The complete ten-package revision table is recorded in the readiness JSON.
The toolchain, lock, Lake config and common helper bytes also match merged d053.

## Elaboration risks checked against accepted supplier conventions

The research source uses the same canonical restricted state and product
`NormedSpace` instances as the accepted selected attachment, and the same
explicit `@ContDiffOn` product instance in its existential conclusion. Its
finite-reference-jet instances match the accepted generic moving attachment:
the feature norm, scalar commutation, continuous-linear-map module and norm,
then the product norm are fixed before elaborating the coefficients. Its trace
atlas/manifold instances and manuscript nondegeneracy proof also follow the
accepted selected attachment. `import all SpatialStripNonlinearSection` is
retained for the original section's exposed implementation dependencies.

The remaining concrete elaboration checks are the structure projection
reductions in `sectionMap`, the conversion of the retained `principal_smooth`
and `zeroth_smooth` fields to the original supplier proof arguments, and the
final tuple's `hSmooth`, `hZero`, `hCore` types after `let P`. These depend on
canonical instances and literal definitions, not on an additional mathematical
hypothesis. Keep the direct `exact` proofs and avoid speculative rewriting or
unused `change` tactics until an actual diagnostic requires a fix. The shared
selected-reference argument order, coefficient-constructor argument order and
native-section supplier outputs match the merged accepted sources.

No missing same-reference Fredholm field was found in `MovingReferenceReadout`,
its retained frame/compact tube/raw tube, or their constructors. The available
`moving_geometricDerivative_isFredholm` bridge still consumes Fredholmness of
the exact frozen `C.tube.spatialLinearization` built from this same `G/F`.
Do not infer that premise from geometry or identify a separately selected
analytic packet merely because it has the same center map.

## Generic-only alternative and recommendation

Dropping the selected-reference import gives a much smaller graph: thirteen
added modules and six added fresh checks. It would produce coefficients for a
supplied tube, finite readout, background/domain and their compatibility
properties. It would therefore retain the representation inputs which the
actual selected-reference construction was intended to discharge. It is a
useful lower-level wrapper, but does not replace the reviewed actual constructor.

Because the actual constructor's forty-five-check classification fits the
existing controller and its inherited receipt constraints are consistent,
prefer the reviewed selected-reference consumer after the core acceptance
gate. Keep the three existing open predecessor obligations and the exact
same-section geometric Fredholm attachment explicit; this construction does
not supply smooth recovery, a native atlas, a new weight or that Fredholm fact.

## Reproducible planning evidence

The following JSON files are under
`.lean-ci/relative-universal-f0de/evidence/`:

| File | SHA256 |
| --- | --- |
| `retained-consumer-activation-import-delta-e2c.json` | `19373db038706731a31e59eca3e103f7942821eb7470b013cf2cd97da18839c6` |
| `retained-consumer-cohort-comparison-e2c.json` | `1411b5466f1cbb3d715a0175d16667347bde42d53f6ec41495090dd63393fb2a` |
| `retained-consumer-baseline-receipt-consistency-e2c.json` | `7a3e66edf95ec0efd15600601934c7605433d9aecb0d85b3f4ed1b5f27817e1d` |
| `retained-consumer-pr173-baseline-crosscheck-e2c.json` | `5c87ebf1dd89fde1756bfa9129bdb2e1854b07e51de358b17812559a03f79b4f` |
| `retained-consumer-activation-readiness-e2c.json` | `c042e84afdbd10685fb6709a803436dd0ffbf99bdc1204a88b4c81de2f681f48` |

The frozen research source SHA256 remains
`c22f7165eb2cbebb43d3367e4e0603690be1a94277448c435a35649902e3fff0`;
its original contract note remains
`8a5133eb49184e7669772d70fb8577a5867b3d2875703fbdd49732b057cd82ba`.
