# Independent original-contract and manuscript review

## Review status

Reviewer: the independent `claims_review` agent for session `ea068c728e33`.
The reviewer did not author or edit the injectivity implementation. The
reviewer authored the separate exhaustive `Audit.lean` and these review
notes; the implementation author must independently review that audit.
This is a completed source-level mathematical and original-contract review
of the twelve implementation modules at the hashes below, not compiler,
artifact, or action acceptance. The original action remains Open until its
acceptance gates pass. Final review must inspect the actual emitted theorem
types and definition bodies as well as fresh bound compiler evidence.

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
The central continuation component is never translated in the original
preglue. On the autonomous exterior, the negative preglue equals
`u(s+R,t)` and the positive preglue equals `u(s-R,t)`. To compare a recovered map `m_R`
with the fixed autonomous strip `u`, the physical readbacks are
`shiftedPhysicalMap R m_R`, which evaluates `m_R` at `s-R`, and
`shiftedPhysicalMap (-R) m_R`, which evaluates it at `s+R`, respectively.
These recenterings undo the autonomous component's original placement;
they do not change the literal maps in the injectivity conclusion.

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

## Initial alignment review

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

## Complete source-level implementation review

The following source snapshot was independently read. Subsequent changes
require delta review; a matching source hash is not itself compiler evidence.
All Lean paths in this table are under
`JainFirst/Unconditional/ContinuationInjectivity/`.

| Source | SHA256 |
| --- | --- |
| `Alignment.lean` | `8e23f9d121d65ff8327c67fddc9ff0f0262569ff2940f4925999481c80c23bf5` |
| `RetainedAlignment.lean` | `181ba8774fb0fcbea70b26ff825bb46aaacce0071e17ac23c0c7586065b00c49` |
| `PhysicalMaps.lean` | `da27456867d135c455ee289cc36234e637c61fb303e5488f734b137bdf737fd2` |
| `Injectivity.lean` | `4849ee3f85b33bb68613632cda8f180786a7232d3776a09da81c1b278526d933` |
| `ManifoldShiftIntegral.lean` | `38a72f3d8cf7b0658addfa1af2befa6bfb59b954d9ac36a3b8ce34010adc24b8` |
| `PhaseKernel.lean` | `7e9be697692cc50c417ba56de535cb049b56ec2a0fc748840e282c3af43f0ebe` |
| `ReferenceDerivative.lean` | `b0362bcef2c7cfde5cc8003863ee0af826a10ef6ed6d7d15a068f5e1575ef6e1` |
| `KernelPhase.lean` | `0d7b2f314b689e7c44796aa79e639fef2799f63a98497e6bff4de44ee8e9f5fb` |
| `SameReference.lean` | `7d8b8c30ceaa5a49eaba537abfb29f8a96a55448238583e9edcf44c8e9ae0a5e` |
| `RetainedInjectivity.lean` | `50aaf84bb4798b0590a03653eed4395994954a18e0f52e9ef8ada46b0a924186` |
| `RetainedFamilies.lean` | `96edf03684c5728e7172c61bb9cd1b6526aa8c9481eba7ef53df703f215afeb2` |
| `Paper.lean` | `11823fc90d85d7f14b3fa43d5895917c13181f101c8eefe879787b377d82fe75` |

### Reviewed elaboration repairs

The source table includes the independently reviewed elaboration repairs:
explicit product-model notation and namespace qualification; explicit strip
interior and derivative-composition arguments; a local `T2Space` instance
derived from the existing normed additive group; removal of an unused
manifold assumption from the zero-diagonal derivative lemma; and a
right-hand-side-only normalization rewrite that preserves the tangent
vector `(1,0)`. The paper consumer also removes an unused-variable linter
suppression. None of these repairs adds a mathematical premise or changes
the original state, phase, sign, or conclusion.

The final `RetainedFamilies` repair moves the already required
`ProperSpace X` instance into the initial generic variable block, before
`BreakingFrameFamily` is mentioned, and removes its later duplicate.
The original frame-family type already requires that instance. The exact
repaired source hash above was independently recomputed after recovery;
its structure fields and theorem statements are otherwise unchanged.

The exhaustive audit source remains frozen at SHA256
`4d5293df3690dceea2fb50740698407f7fffd64c0e9f6307c57edefd38a3fd70`.
Its eventual emitted types and definition bodies still require review.

### Exterior comparison and neck alignment

`RetainedAlignment` discharges the whole-exterior hypothesis of `Alignment`
using the same `T`, the same state and its original regional membership,
the original exponentially small source norm, and the original uniform
readout coefficients. It first applies the existing physical displacement
theorem and then the literal retained preglue `beyond` formula. It does not
replace a tail estimate with local component convergence. Compact and full
moving targets have the actual isometric ambient readers required here.

`PhysicalMaps` derives compact-open convergence and eventual membership in
any prescribed open neighbourhood from that exterior estimate. Its
`physicalShift a m z = m (z - (a,0))` uses the same component-position
convention. `Injectivity` combines this convergence, the finite-window
alignment theorem and a local phase-uniqueness hypothesis. That hypothesis
is intermediate only and is discharged in the final retained theorems.

### The original physical phase, without a new uniqueness premise

`ManifoldShiftIntegral` moves translation into the smooth compact kernel,
proves differentiability under the integral, and proves continuity of the
derivative for arbitrary compact-open families of physical maps. The
manifold is generic; the argument does not discard the moving target's
planar factor. `PhaseKernel` constructs a smooth compact extension near the
fixed original support and actual inverse chart. The kernel equals the
original phase on an open neighbourhood and is zero off the original test
support. It is an analytic representation of the supplied phase.

`ReferenceDerivative` differentiates the actual inverse of the augmented
original tube. Its fibre derivative is the original zero-state frame,
by the original frame/inverse identities. The diagonal derivative lemma
has the correct sign: if `K(z,u(z)) = 0`, then the kernel's first-variable
derivative in direction `(-1,0)` equals its target-variable derivative
along the original longitudinal tangent.

`SameReference` proves the global zero diagonal from the original centre
agreement **only on the test support** and the kernel's vanishing elsewhere.
This point is material: the original reference does not assert global
centre agreement. Normalization of the supplied physical covector gives
derivative `+1` for the auxiliary integral parameter in
`F(r,m) = stripShiftIntegral K (1,0) m r`, which uses `m(z + r(1,0))`.
The literal physical shift is `physicalShift a m(z) = m(z - a(1,0))`, so
its original phase equals `F(-a,m)` and has derivative `-1` at the reference.
`KernelPhase` applies the existing continuous scalar derivative/unique-root
result to `F` and compares the roots `-a` and `-b`, obtaining `a = b`.
The conclusion is small-shift uniqueness for the literal original
`physicalPhase`, with no new derivative, strict-monotonicity or
root-uniqueness input. This sign distinction is already present in the
proof; the clarification changes only this explanatory paragraph.

### Final original-state statements

The two `RetainedInjectivity` functions preserve the exact state family and
the exact reference tube from the supplied `T`. They retain the full chart
source, chart graph, test and normalized covector. The physical functional
pullback holds on the whole original region, so the original sliced state
has phase zero. The negative and positive recenterings are respectively
`R` and `-R`. The conclusion compares the unshifted literal original tube
maps and returns `R = R'` above a later per-breaking threshold. Only that
threshold changes. No energy, native membership, physical closeness,
independent phase uniqueness, replacement inverse or replacement state is
a final premise.

`OriginalSlicedCorrections` is an explicit record of nineteen original
correction/phase fields. Its constructor and projections must be checked
by the audit, along with the bodies of `map`, `NeckInjective`, and the
family/paper predicates. The record contains no injectivity conclusion.
The theorem is stronger than needed for recovered solutions: it applies
to any original states satisfying these already supplied quantitative and
phase properties. Equation-zero, inverse and smooth-recovery data need not
be repeated as additional inputs. Equality of native recovered maps gives
the literal map equality used in the theorem.

### Exact projection from the original peer records

The proof deliberately imports only accepted main-compatible interfaces.
It does not compile or publish the still separately owned peer phase and
correction producers. Their source-level correspondence was independently
checked against the pinned versions above and these additional PR #193
files at `fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`:

| Peer file | Git blob |
| --- | --- |
| `Finite.lean` | `c4450b8d7ca716af9ab0fb55f716e75b7e127373` |
| `FramedFinite.lean` | `908253a500534b5ca58cd2fd2b196c5b8e2df9d9` |
| `FramedFiniteContinuity.lean` | `901ed2b99a575ec1fe75eb5f0e3dfad192500250` |
| `PhaseContinuity.lean` | `2a0d583f1e3b0334eb0f7ecb2faafc736c8a12d4` |
| `PhaseFinite.lean` | `a979762aae7161ebf3b4fb387a6c8b0577e1b230` |

For a fixed member `i`, use the already restricted coherent family `S'`
whose threshold is at least the original phase neck. The projection is:

| Injectivity field | Original source |
| --- | --- |
| `threshold`, `start_le` | `S'.family.threshold`, `S'.frames_start_le_threshold i` |
| `rate`, `constant`, `rate_pos` | `S'.family.rate`, `.constant`, `.rate_pos` |
| `state` | `S'.correctionAt i` |
| `regional`, `norm_le` | The region and exponential-bound clauses of `S'.family.correction_spec` |
| `referenceNeck`, `reference_start` | `(F i).neck`, `(F i).start_le` |
| `test`, `chart`, source, graph, normalization | The same fields of `(F i).reference` |
| `centre` | `reference.centre_tube (reference.test_support hz)` |
| `functional` | `(F i).functional` on the same included later neck ray |
| `pullback` | The equality conjunct of `(F i).whole_region_pullback` |
| `slice` | `S'.correction_phase_zero`, using `physicalPhaseExtension_on_ray` |

The later threshold changes no state: the peer theorem
`later_correctionAt` states literal equality with the previous selected
state. The remaining subtype reindexing uses the original threshold
inequalities and proof irrelevance. No field requires stronger phase data
than the original producer. This review establishes the mathematical and
typed-source correspondence; it does not claim that a direct Lean adapter
importing those unaccepted peer modules has been compiled in this branch.

The implementation author's explanatory note
`docs/continuation-injectivity-original-input-map.md`, SHA256
`7b125db0d0564d05822e8309a5e9130f1a481cd0aeb211d23bb03526a79c3d8b`,
was independently checked and agrees with this projection.

### All original paper cases

`PaperNeckInjectivity` is a dependent match on the exact existing
`PaperContinuation` and supplied `RetainedPaperFrames`. The eight compact
constructors are `ordinary`, `compactPhysical`, `compactFinal`,
`ordinaryToIncoming`, `incomingToOrdinary`, `selectedCompact`,
`ordinaryToSelectedIncoming`, and `selectedIncomingToOrdinary`.
`selectedMoving` retains its supplied direction and the full moving
target. Every branch quantifies all stored members and both breaking
signs through `CompactNeckInjectivity` or `MovingNeckInjectivity`.
Nonstationarity is exactly the allowed autonomous-component condition.
The final paper theorem uses only nonnegativity of the original positive
paper weight. No restricted surrogate of the original constructor set
was introduced.

### Source-review conclusion and limits

No mathematical mismatch with the original action or manuscript was found
in this source snapshot. The new deduction preserves the original state,
phase and geometry, and it derives the two major omitted arguments: whole
exterior neck alignment and uniqueness for the same normalized physical
phase. No manuscript correction is indicated. The producer's existence,
the original four blueprint prerequisites, and complete theorem/build
acceptance remain separate obligations.

## Current-main and recovery boundary

The independent pre-reset input comparison against main
`11cef0cf46c9ea1b5b8c2ec100265d55b6ea611f` covered all 3,089 transitive
project sources outside the owned thirteen roots and seven original
configuration, instruction and common-controller files. All 3,096 local
SHA256 values and Git blobs matched independently fetched, untruncated
remote trees. The exact input inventory SHA256 was
`fa89430f2a98272338d9cb14cbad50138d3ecfe74e4205afa6e231621df8cb83`.
This is a source-compatibility result; it does not authenticate a new runtime
or establish compilation of the new owned modules.

The entire `paper` tree is identical at baseline `3743428` and reviewed main
`11cef0`: `85edb565b6aaf3b0ab24785e317ec7f807007a30`. The reviewed simplified
manuscript has Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`.
Both root-tree entries and the untruncated six-entry paper tree were fetched
again after the executor reset, confirming that the manuscript did not drift.
No paper amendment is indicated for this injectivity deduction. This is not
a validation of every still unfinished analytic construction in the paper.

The executor reset destroyed the private compiler workspace. These review
notes were restored from immutable source checkpoint
`245043b7a7cc7283afcb0c0de755dade0d609230`, and the known reviewed source and
manuscript updates were reapplied explicitly. The reset did not produce an
audit or common-fresh result. The lost fourth diagnostic packet is not
available for complete byte reconciliation. New fresh compiler and exhaustive
audit evidence must be produced and independently checked before acceptance.

## Remaining review gates

Inspect actual final public types and all semantic contract bodies emitted
by the exhaustive audit; confirm that the implementation still matches the
reviewed sources (or review each later delta); check exhaustive actual-origin
axiom results; inspect fresh compiler receipts and bound inputs; and
independently review the final current-main diff before merge or status
publication. The source-level sign, all-case, original-field and manuscript
checks above have been completed, but cannot substitute for these gates.
