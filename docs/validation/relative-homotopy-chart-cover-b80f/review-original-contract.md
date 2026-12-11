# Independent original-contract review

Reviewer: `claims_review`, session `b80f3b2f73a1`, 10 December 2026.

Status: **partial source review, before compilation**. The first four generic modules
listed below were read independently in the local checkout before its executor
went offline. The native attachment and source reassociation were subsequently
read from their exact repository blobs through the GitHub connector. This document was reconstructed from that review for a remote
checkpoint. The final selected-family attachment, compiler output,
exhaustive declaration/type/axiom records, final diff and publication have not
yet been reviewed. This document does not accept a blueprint status change.

## Original action

The reviewed action is exactly
`continuation-analysis--parameter-chart-cover`, as read from
`blueprint/milestones.json` at main
`30dfdad5fc88cc08436c3f1e4a98f24134aad287`:

> For the retained relative family H_{τ,c}, its native zeros with τ > 0,
> over all required stages and ordered complete chord pairs, admit a
> countable cover by the joint native zero charts of
> continuation-analysis--parameter-sections on open subsets of X_j × Λ_c,
> where X_j is the separable retained state space times the geometric
> parameter line. The chart correspondences preserve the literal native
> map, τ and c.

Its three prerequisites remain exactly:

1. `continuation-analysis--parameter-data`;
2. `continuation-analysis--parameter-sections`;
3. `cylindrical-test-curves--member-chords-finite`.

The original assumptions retain the selected cylindrical and comparison
members, the two-sided relative parameter space and the original weight.
Only positive-neck chart domains are requested. Zero-neck relative boundary
charts and identity-face regularity remain separate obligations.

## Mathematical deduction

For fixed complete endpoints and the exact retained family, form the native
zero carrier as a subtype of

`(ℝ × Λc) × C(ChordInterval × ChordInterval, M)`.

Membership asserts the actual native continuation solution with the family's
parameter-dependent boundary tracks and unchanged full endpoints. The
topology is the inherited topology of the literal neck, relative parameter
and compactified map. The target need not be compact: second countability of
the actual target and compactness/local compactness of the source square
suffice for second countability of its continuous-map space.

The local predecessor supplies a chart at every native zero, with the
original completed state space, section and a homeomorphism of its zero
locus onto an open native neighborhood. Restrict those same charts to the
open condition `0 < τ`, retaining their original section, weight, planes,
tube and exact physical readout. A Lindelöf/countable-subcover argument then
selects a countable subfamily of those literal charts. It does not replace
the local section or choose a new geometric datum.

The hypothesis that every original zero has a local native chart is the
explicit output required from the still-open parameter-sections prerequisite.
It is not a countable-atlas assumption. No Fredholmness, universal
surjectivity, regularity, energy bound, finiteness of solution sets or
compactification hypothesis is required for this deduction.

The theorem must preserve all three readbacks, `map`, `τ` and `c`, on every
represented zero. Preserving only the auxiliary parameter is insufficient.
Separability must concern the original weighted state space times the real
neck coordinate, rather than an unrelated substitute source.

## Actual families and endpoint carriers

The compact case uses
`NativeRelativeContinuation.selectedCompactRelativeData Qf Qr bf br` on
`Dart E → UnitSphere`, with one original Hilbert relative parameter. The
selected forward and reverse members are fixed. Both round-trip ends are
the original base datum `A`.

The moving case uses
`NativeRelativeContinuationMoving.translatedData Kfirst.family Ksecond.family
bfirst bsecond`, with two independent original Hilbert relative parameters.
It must not silently substitute the older central-only `selectedData`
construction. Its target is
`CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)`; the two
explicit sphere factors lie outside `RemainingDart`.

The moving lower track is the literal `lowerTrack` at the neck parameter,
and the upper brane remains fixed. Both round-trip endpoint supports are
`movingLowerTrack ... forward chordStart`, by `lowerTrack_chordStart` and
`lowerTrack_chordFinish`. Therefore both entries of an ordered round-trip
chord pair come from the same complete starting-graph carrier. The one-way
comparison's input and output carriers are on opposite graphs and cannot
simply be reused as the round-trip pair.

For a fixed finite graph, the set of stages is finite, the direction set is
finite and each relevant full chord carrier is finite by the original
member-chords theorem. The final countable union must include every proper
stage `edge ∉ s`, including `s = ∅`, and every required ordered full pair.
Its parameters `p*` and the selected member parameters `b*_s` stay fixed;
the union does not range over independent reselections of those data.

## Source and manuscript correspondence

The inspected manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3.1, particularly
the paragraph “Uniform curvature along the relative homotopies” and its
following compact-family discussion. It fixes the two selected parameters,
allows the two relative moving directions, treats zero neck as the identity
face and retains the selected comparisons in the infinite-neck limit.
The countable-chart argument is an analytic support step for the subsequent
genericity assertion. No manuscript correction is indicated by the proposed
countability deduction.

Existing
`NativeSelectedContinuationRegularityGlobal.nativeCarrier_secondCountable`
is the fixed-family topology template. Existing relative-section realization
and weak/core-zero recognition theorems do not by themselves establish the
full completed native zero homeomorphisms required here. The local-chart
producer must consequently remain visibly attached to the precise
parameter-sections prerequisite until that prerequisite is independently
completed; it cannot be described as already constructed by the weaker
realization APIs.

## Source review of generic modules

The following source files in
`JainFirst/Unconditional/RelativeHomotopyChartCover/` were independently read
in full:

- `Charts.lean`: the `JointZeroChart` record has the required actual local
  homeomorphism as an explicit input, with separate literal map, neck and
  relative-parameter readouts. Its positivity restriction retains the exact
  source section and physical-map function. Both source and native domains
  are open in the intended spaces. The restricted homeomorphism and its
  inverse are obtained from the supplied homeomorphism, with positivity
  transported by the exact neck readout. The Lindelöf argument selects a
  countable subset of the supplied chart indices; it does not construct an
  unrelated atlas or assume a countable cover.
- `NativeCarrier.lean`: the carrier is precisely the inherited subtype of
  joint parameters and full compactified maps with a witness of the supplied
  `ContinuationStrip`. The lower and upper tracks may depend on both actual
  parameters. The three observations are the corresponding literal product
  projections. Second countability precedes and is independent of any chart
  selection. Positive neck is an open subset in that original topology.
- `Weighted.lean`: the source is the retained `StripW1p δ planes 4 × ℝ`.
  Its topology and norm are unchanged, and the original weighted-jet
  second-countability theorem supplies separability. Both compact one-factor
  and moving two-factor original Hilbert parameter products are treated.
- `Families.lean`: the countable dependent union selects charts only for an
  already fixed problem index. Its representation theorem preserves the
  same problem tag and all three observations. The hypothesis `[Countable K]`
  must still be discharged by the retained finite stage/direction/full-chord
  construction in the final specialization.

These source-level deductions are mathematically sound. They do not prove
the still-open local completed native-zero chart producer.

Two further modules were read in full from these exact Git blob identities:

- `Reassociate.lean`, blob `7fcc9e936cb8ad283df82b9ab12cb6f80cb8e05e`:
  `OriginalZeroChart` is externally indexed by the original section,
  physical readout and source domain on `State × (ℝ × Parameter)`.
  Its source-zero homeomorphism is transported by the canonical product
  homeomorphism to `(State × ℝ) × Parameter`. The section and readout
  are their literal composites, the domain is the literal preimage, and
  both the forward native point and inverse original coordinates are
  retained. There is no second local chart producer or section choice.
- `Native.lean`, blob `a807fe54d46bd052b8eaf8c0006effb2fc0b1f1d`:
  `OriginalWeightedCharts` binds those same immutable inputs to the
  actual native carrier and `StripW1p δ (planes j) 4`, with the original
  `StripLp (E := Fibre j) 4` target. Its countability theorem takes only
  the stated pointwise local-chart coverage in addition to the concrete
  target/parameter second countability. Its result exposes the selected
  indices, source separability, positive-source openness, exact native
  point, neck, relative parameter, membership in the original source
  domain, vanishing of the original residual, and equality of the original
  readout with the same native strip map.

These two source-level deductions also pass mathematical review. They resolve
the material attachment concern raised during the first review:
`JointZeroChart` owning its section/readout fields did not alone tie those
functions to the producer's actual choices. The new external indexing does
tie them, before extraction, and the conclusion explicitly recovers them.

The current upstream atlas handoff at PR #173 source
`cdce14e4c799e9612f29cf095e6f989f68a40e2d` was additionally checked.
It requires precisely the same original full compactified-map product
topology, the source `X × (ℝ × (Λ × Λ))`, and the literal forward readout
`(b,p) ↦ (p,(S p).map b)`. It explicitly keeps the completed local
native homeomorphism unfinished. Thus source reassociation resolves a
coordinate-grouping difference without assuming an additional analytic
producer. It does not claim the upstream atlas is already constructed.

## Pending independent checks

- Read the final retained-family modules and check every original clause;
  verify the already reviewed generic exact section/readout and weight/planes
  attachment survives the final complete diff.
- Confirm the full required finite stage/direction/complete-chord construction
  covers both compact and moving cases without reselecting retained data.
- Check all exposed definition bodies as well as complete theorem types,
  including hypotheses hidden behind aliases or structures.
- Check fresh owned-root compilation, exhaustive originating declarations
  and recursive axioms, and exact source/output bindings.
- Review the final complete diff against the then-current main, preserving
  all peer work and original prerequisite edges.

The local executor went offline during the review. No compiler result or
build acceptance is inferred from this source-level mathematical assessment.
