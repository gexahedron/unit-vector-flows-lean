# Independent original-contract and manuscript review

## Review status

Reviewer: the independent `claims_review` agent for session `ea068c728e33`.
The reviewer did not author the injectivity implementation. This is a
preliminary source review, not compiler, artifact, or action acceptance.
The original action remains Open. Final review must inspect the complete
original-family consumer and actual emitted theorem types.

Baseline main: `3743428f6731f92240cbec759b8eb67904d9543e`.
Owned claim: issue #200, exactly
`continuation-maps--breaking-injectivity`.

## Original contract

For every allowed breaking `b` of an original retained continuation problem,
let `C` be the already supplied coherent correction family. It fixes a neck
threshold `N`, a positive decay rate, correction bounds, the original positive
weight, source and target completions, frames, phase slice, and a particular
state `x(b,R)` at every `R >= N`. The recovered map is the literal original
tube readout of that state. The conclusion is that some `N_b >= N` makes
equality of two such native maps imply equality of their real neck lengths.

The conclusion is per breaking. Neither finiteness of a new carrier nor a
single threshold over all possible parametrized strips is necessary here.
The central continuation component is never translated. The nonstationary
autonomous component is read at `s-R` for a negative breaking and `s+R` for a
positive breaking, corresponding to `shiftedPhysicalMap R` and
`shiftedPhysicalMap (-R)` respectively.

The original four prerequisites are unchanged:

1. `continuation-maps--breaking-coherent-corrections`.
2. `continuation-maps--breaking-phase-slice`.
3. `continuation-maps--breaking-smooth-recovery`.
4. `continuation-maps--breaking-physical-jets`.

The first two remain separately owned open constructions. Smooth recovery
and physical jets have accepted conditional deductions. A checked injectivity
deduction would therefore remain conditional on its original predecessors;
it must not be presented as construction of the correction family or inverse.

## Exact peer interfaces inspected

PR #143 was read at `25f9fa2018f6d182d0d38b7d9b98f9e15faa54ae`.

- `ContinuationPhysicalPhase/ReferencePhase.lean`, Git blob
  `3d8d9a4718bbedfb115b98dba854fb247c9a068c`, defines
  `OriginalReferencePhase` on a generic finite dimensional model manifold.
  It fixes an actual reference tube, its full-radius partial inverse chart,
  one compact phase test, centre agreement with the original autonomous
  strip, and the normalization of the physical longitudinal derivative.
  Its `phase`, `domain`, `phase_zero`, and `pullback` retain that reference.
- `ContinuationPhysicalPhase/PaperPhaseContract.lean`, Git blob
  `8c9e9744541db6b7852aefee8445fbfc108b19b6`, defines
  `OriginalPhysicalPhaseSlice`. The `whole_region_pullback` field identifies
  the physical phase of every original regional tube map with the actual
  source functional. This supplies phase zero from membership in the same
  kernel. The compact and moving adapters preserve both signs and all nine
  original paper constructors.

PR #193 was read at `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.

- `ContinuationCoherentCorrections/CoherentFamily.lean`, Git blob
  `87252af420ed965100c27425a551a4cf55dda578`, restricts the already selected
  family by `S.later` and explicitly identifies each restricted
  `correctionAt` with the original state. It retains supplied inverses and
  physical phase data.
- `ContinuationCoherentCorrections/Paper.lean`, Git blob
  `750b5997698d742dadc99aee2d2a40194c5b95d4`, covers the nine original paper
  constructors and both signs without supplying the still-open sliced
  inverse.
- `ContinuationCoherentCorrections/OriginalFrameData.lean`, Git blob
  `d254c0e43875c279123736d4284a40ad6c323bf9`, is literal reindexing of a
  supplied family, not a geometric replacement.

These inspections establish interface compatibility, not compiler acceptance
of either peer PR. Their source and publication remain with their owners.

## Required mathematical deductions

The ordinary two-phase proof is a useful template, but its final theorem
cannot simply be applied to moving continuation ends. Its phase-position
kernel is specialized to mixed-stage sphere-product tubes. Here the local
phase argument must use the actual supplied `OriginalReferencePhase`, which
also covers the full moving target and retains its planar factor.

A complete proof can proceed through the following deductions.

1. Derive uniform physical displacement of the actual corrections from their
   original exponentially small weighted norm and the same finite readout
   coefficients. `ContinuationJets/Displacement.lean` supplies existing
   relevant same-family estimates.
2. Combine displacement with the literal retained preglue formula on the
   entire autonomous exterior, including its infinite tail.
3. Apply the original nonstationary strip's finite-window self-translation
   detector. Equality of two recovered maps then makes the difference of
   their neck lengths arbitrarily small on a sufficiently late ray.
4. Derive local uniqueness of small shifts for the same fixed normalized
   physical phase. Its compact support and smooth inverse chart give the
   normalized nonzero shift derivative. This can be handled by the smooth
   compact kernel and integration-variable shift, or by a suitably justified
   local first-jet argument. It cannot be an additional final hypothesis.
5. Apply the whole-region phase pullback to the same supplied sliced states.
   Both end readouts have phase zero; their shift difference is small by the
   preceding detector, so local uniqueness makes that difference zero.
6. Expose actual compact and moving consumers, both signs, all nine original
   paper constructors, and the literal native map equality.

Local convergence on the components alone does not establish Step 3 for
arbitrarily separated necks. The whole exterior estimate is essential and
must be derived, not silently added to the final original action.

## Preliminary implementation review

Inspected `JainFirst/Unconditional/ContinuationInjectivity/Alignment.lean`
with SHA256
`8e23f9d121d65ff8327c67fddc9ff0f0262569ff2940f4925999481c80c23bf5`.

Both generic alignment statements are mathematically sound at source level.
They assume whole exterior comparison and prove eventual smallness of the
neck difference; they do not assume phase uniqueness or neck injectivity.
For negative breakings, after ordering `R' <= R`, the point `s-R` lies in
both exterior regions because `R >= 2(W+1)` and `|s| <= W`. This compares
the original autonomous map with its shift `R'-R`. The positive case uses
`s+R` and shift `R-R'`. The distance triangle inequality and two errors
less than `d/3` supply the finite-window detector. The unordered case follows
by symmetry. No translation of the central continuation component occurs.

This module alone does not establish the original action: its exterior
comparison premise still needs the actual-data consumer, and exact
injectivity still needs the same-phase local uniqueness argument.

## Manuscript correspondence

Inspected `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

Section 3 uses ordinary continuation and finite one-dimensional boundary
identities. Section 3.1 applies breaking and gluing to the moving-boundary
comparison, retaining the actual compact target window and original labels.
The detailed isolated-strip argument later in the paper explicitly uses a
compactly supported normalized covector, the inverse tubular phase,
continuity of its shift derivative by translating the integration variable,
strict monotonicity, and exclusion of large shifts by a finite interior
window and asymptotic chord limits.

The proposed same-phase continuation-neck injectivity is consistent with
those arguments. No manuscript amendment is indicated by the original
contract or the preliminary alignment proof. A manuscript edit must not be
used to conceal any unproved phase or exterior-comparison assumption in a
future implementation.

## Remaining review gates

Review the completed source, its actual final public types and all relevant
contract bodies; verify both signs and all paper cases; verify that every
phase-uniqueness and exterior-comparison hypothesis is discharged from the
original predecessor conclusions; check exhaustive actual-origin axiom
results; inspect fresh compiler receipts and bound inputs; and independently
review the final current-main diff before any merge or status publication.
