# Independent original-contract review

Reviewer: `claims_review`, session `b80f3b2f73a1`, 10 December 2026.

Status: **source-level mathematical review passed; only partial compiler evidence**. The first four generic modules
listed below were read independently in the local checkout before its executor
went offline. The native attachment, source reassociation, actual-family wrappers,
finite endpoint carriers and native aggregate were subsequently read from
their exact repository blobs through the GitHub connector. This document was reconstructed from that review for a remote
checkpoint and updated after the local executor recovered. The ten implementation modules and final audit design have now been reviewed
at source level. Complete fresh compiler output, executed exhaustive
declaration/type/axiom records, exact final cohort binding and the final
publication diff remain pending. This document does not accept a blueprint
status change.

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

## Actual-family, endpoint-carrier and aggregate review

Three additional modules were independently read in full:

- `Selected.lean`, blob `18af0ceac9fe191758272481cafae93b510ac4fd`:
  the compact application uses the literal
  `selectedCompactRelativeData Qf Qr bf br`, with its single original
  Hilbert relative parameter, the actual sphere-product fibre, fixed
  original boundary labels and two full chords of the original base
  datum. The moving application uses the literal `translatedData`,
  both independent relative Hilbert directions, the true
  `RemainingDart edge` target, the actual neck-dependent `lowerTrack`
  and unchanged upper support. Both full endpoints are from the
  same starting-graph carrier. The supplied original sections,
  domains, readouts, weight and planes remain explicit.
- `Carriers.lean`, blob `cebb3ff5f6735c8ba3315519484b4d10c013a375`:
  all five finite dependent full-pair carriers are the intended ones.
  Ordinary stages, including empty and final, use the same selected
  `P` and the existing `chordFiniteness` theorem. Physical isolated
  ends use the same `Q.data p i` and the finite-carrier field of
  `hQ p i`. Their final-frame counterparts use the actual
  `chordFinalFrameChordEquiv`, retaining the exact moved lower
  support and unchanged upper support. The moving carrier is the
  dependent sum over every `{s : Finset E // edge ∉ s}`, both
  directions and both full starting-graph chords, at the same
  `retainedData hQ W p s (b s)`. No new finite-chord premise or
  finite-strip assertion is introduced. A speculative recommendation to use `letI` was subsequently withdrawn:
  the actual Lean 4.36 style checker requires the anonymous `let` form for
  these proposition-valued instances. Returning to that form changes no
  mathematical hypothesis or deduction.
- `AllProblems.lean`, blob `44eee0cb6696e320c6f58dbd5dea8ca3a22e775d`:
  the generic family selection is actually composed with the native
  carriers and original weighted chart construction. The result is one
  countable tagged set, with unchanged problem tag, target, family,
  boundary tracks, full endpoints and one original weight. Its represented
  sources retain the original domain, original residual equation and
  original physical readout, as well as exact neck and relative parameter.
  It neither restates an assumed countable cover nor assumes regularity.

The concrete attachment was then supplied and independently reviewed:

- `Aggregate.lean`, blob `7f8f0f7417e57e180a9c97f5e5d771a0f81c2939`:
  `ordinary_allStages_countableNativeJointZeroCover` installs the original
  full-pair finiteness of the same selected `P`, then applies the native
  aggregate to `selectedCompactRelativeData` at every ordinary stage.
  `retainedMoving_allStages_countableNativeJointZeroCover` installs the
  actual moving full-pair finiteness at the same `hQ`, `W`, `pstar`
  and `bstar`. Its two directions use exactly `K s d` and
  `K s (!d)`, with the same selected parameter array `β` in the
  corresponding order. Both full endpoints stay on the original starting
  graph. These two explicit applications discharge the concrete finite-tag,
  target-topology and Hilbert-parameter topology requirements rather than
  leaving the substitution to prose.

All ten reviewed source-level mathematical deductions pass. The concrete
finite carrier types fit the native aggregate. The final specialization
resolves the requested original-action attachment for the ordinary and moving
collections, including every relevant full pair and the empty stages.
Physical isolated-end and final-frame finite carriers remain exact concrete
suppliers for the same generic compact/native aggregation.

The two `hp` binder names in the displayed Aggregate source are unused;
the requested `hp` to `_hp` correction is purely a linter correction.
The previously reviewed local Charts correction only adds
`change 0 < q.val.1.2` before an inverse positivity rewrite.
The reviewed Native correction likewise only renames an unused binder.
The Families, AllProblems and Carriers anonymous-let style corrections do
not alter their types or mathematical premises. Exact final corrected bytes
must still be bound to the successful full validation cohort.

## Audit design and independently observed local evidence

The final audit source, blob
`70da4eec7d13e3e607f0299a1215663a86d11137`, was compared with the
previously inspected audit. Its ten originating implementation modules and
64 required public heads include both chart constructors, not merely the
inductive names. The full constructor types therefore expose the local
producer hypotheses hidden inside those records. The audit emits complete
closed types and all 17 required definition bodies through a checked
lossless Expr DAG, preserving binder kinds and universe names. It enumerates
all declarations by their actual originating module, including private and
generated declarations, and recursively permits only `propext`,
`Classical.choice` and `Quot.sound`.

This is a source review of the executable audit design. No completed audit
execution or emitted full-type/body evidence has yet been independently
accepted.

The local four-root incremental plan, summary and both execution logs were
read independently, and all four current source SHA-256 values were
recomputed and matched. The first run compiled Charts, Reassociate and
Weighted, but failed because Families triggered the proposition-valued
instance-style warning. The corrected run compiled Families and exited
successfully. Its summary explicitly states `acceptance: none` and
`status: incremental-build-passed`.

The exact successful bounded run is
`1796867357945284811`; its plan names source commit
`4076f11344fd3f141c7c972b1a5789c6209789fc` plus the recorded local Families
style correction. The checked compiler is Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

| Root | Verified source SHA-256 |
| --- | --- |
| Charts | `1ef92648efe2b2b196e3b20244b5c2cf2ef75f67cdd2f572c7d34284c2dba3ed` |
| Families | `490ffcde1ef46ca85ad6dbaf46208f137ad7af3391bcb66b550228e0b2ed0dd1` |
| Reassociate | `94097da1d3acfe03a8f11abfb0aecf760e8ea72d017ee5ab274ea903b5807388` |
| Weighted | `2ff6bc340d1d7093a81c982fc947bf1cf187c6802c5bb03d38f5604ccec1f34c` |

This is incremental dependency progress, not the fresh owned-root acceptance
gate. There are no strict-results for that bounded run. The native roots,
concrete aggregate and exhaustive audit still require the complete fresh
validation prescribed by the repository.

The synchronized local diff through `4076f113` was additive only in this
contribution's modules, uniquely named manifest and own validation documents.
It changed no peer source, manuscript or blueprint record. A subsequent
read-only remote check found main still at the original baseline
`30dfdad5fc88cc08436c3f1e4a98f24134aad287`.

## Pending independent checks

- Bind the final corrected source cohort to the reviewed exact family,
  endpoint, section/readout, weight/planes and source-domain attachment.
- Confirm the full required finite stage/direction/complete-chord construction
  covers both compact and moving cases without reselecting retained data.
- Check all exposed definition bodies as well as complete theorem types,
  including hypotheses hidden behind aliases or structures.
- Check fresh owned-root compilation, exhaustive originating declarations
  and recursive axioms, and exact source/output bindings.
- Review the final complete diff against the then-current main, preserving
  all peer work and original prerequisite edges.

The executor interruption was recovered and the limited incremental evidence
above was directly checked. No full compiler acceptance, executed audit
acceptance or unconditional proof is inferred from the source-level review.
