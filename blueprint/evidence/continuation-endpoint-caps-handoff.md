# Endpoint-cap handoff for the original relative continuation family

This note records the exact application remaining between the endpoint-cap
modules in this change and the independently developed relative-homotopy and
fixed-boundary-collar modules. **It is not an executed actual-collar attachment.**
The cap implementation does not import the inspected PR #67 modules, and this
note does not promote either endpoint action's status.

## Pinned relative-family source

The inspected PR #67 snapshot is
[`32eb0c811b2ddaf3abd924318d4231ed5cc285e0`](https://github.com/gexahedron/unit-vector-flows-lean/tree/32eb0c811b2ddaf3abd924318d4231ed5cc285e0),
from branch `codex/relative-continuation-homotopies-20261207-f785`.
The declaration names below refer to that snapshot, inspected on 7 December
2026; later revisions must be checked again before an executable integration.
All relative-family declarations below are in
`JainFirst.Pairwise.NativeRelativeContinuationMoving`.

| Pinned source | Readbacks used by the proposed application |
| --- | --- |
| [NativeRelativeContinuationMovingClock.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/32eb0c811b2ddaf3abd924318d4231ed5cc285e0/JainFirst/Pairwise/NativeRelativeContinuationMovingClock.lean) | `clock_negative_tail`, `clock_positive_tail` |
| [NativeRelativeContinuationMovingTracks.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/32eb0c811b2ddaf3abd924318d4231ed5cc285e0/JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean) | `compactClock_stripParameter`, `compactClock_chordStart`, `compactClock_chordFinish`, `lowerTrack_chordStart`, `lowerTrack_chordFinish`; literal `profile` and `lowerTrack` definitions |
| [NativeRelativeContinuationMovingRelative.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/32eb0c811b2ddaf3abd924318d4231ed5cc285e0/JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean) | `translatedData`, `translatedData_exact_tails`, `translatedData_sameComplexStructure`, `translatedData_parameter_zero`, `translatedData_zero` |
| [NativeRelativeContinuationMovingRelativeGeometry.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/32eb0c811b2ddaf3abd924318d4231ed5cc285e0/JainFirst/Pairwise/NativeRelativeContinuationMovingRelativeGeometry.lean) | Actual selected `Kfirst`, `Ksecond`, `bfirst`, `bsecond` binders and `translatedData_uniform_confinement` |

## Preserve the exact selected objects

Fix the original buffered window `WB := bufferedWindow W`, retained member
`A := retainedData hQ W p s b`, original packet witness and weight `δ`, and
original direction `forward`. Keep the actual original comparison families

```lean
Kfirst  : Family ... WB s axes A forward
Ksecond : Family ... WB s axes A (!forward)
bfirst bsecond : HilbertParameters
```

fixed. The family to attach is the **two independent relative-parameter** family

```lean
translatedData Kfirst.family Ksecond.family bfirst bsecond T
  (c : HilbertParameters × HilbertParameters)
```

from `NativeRelativeContinuationMovingRelative.lean`. It must not be replaced
by an earlier single-parameter `selectedData` family. Its definition uses
`shiftedParameter bfirst T c.1` and `shiftedParameter bsecond T c.2`; the two
selected base parameters remain the same `bfirst` and `bsecond`.

Both `input` and `output` are the original full Hamiltonian chords of `A` on

```lean
movingLowerTrack G edge hRef Up hUp WB axes forward chordStart
```

and the same upper support `(upperBrane edge hR s).support`. Their full maps,
not only their intersection-point labels, are retained. The existing
zero-Hamiltonian identity for `A` proves that these original full maps are
constant before straightening.

## Exact family specialization

The universal same-endpoint cap theorem can be specialized with the following
index and functions. This display is an application map for a future Lean
wrapper, not a compiled wrapper in this change.

```lean
P := {T : ℝ // 0 ≤ T} × (HilbertParameters × HilbertParameters)
data q := translatedData Kfirst.family Ksecond.family bfirst bsecond
  q.1.1 q.2
lower q d := lowerTrack G edge hRef Up hUp WB axes forward q.1.1 d
upper q d := (upperBrane edge hR s).support
clock q r := compactClock forward q.1.1 (stripParameter r)
cutMinus q := -q.1.1
cutPlus q := q.1.1 + 1
```

This includes every finite nonnegative neck length, with no upper bound on
`T`, and every pair of relative parameters. The chart pair is chosen before
`P`, these functions, all neck lengths, all relative parameters, and all
solutions. No chart or packet-weight reselection is permitted in the
application.

### Autonomous data tails

At each `q`, `translatedData_exact_tails` gives literal agreement with the
same `A` on

```lean
Iic (-T) ∪ Ici (T + 1)
```

for `T := q.1.1`. Its `hamiltonian` and `complexStructure` fields, restricted
to the left and right rays respectively, supply

```lean
∀ᶠ r in atBot, (data q).AgreesOnSlice A r
∀ᶠ r in atTop, (data q).AgreesOnSlice A r
```

The cap theorem consequently applies to this exact datum, including its
original whole almost-complex structure. It does not choose substitute
endpoint strip data.

### Both lower labels and both end clocks

The two compactified endpoint labels are the same original starting label.
Use `lowerTrack_chordStart` and `lowerTrack_chordFinish` for their literal
readbacks. The physical left and right tail readbacks follow by expanding
`lowerTrack` and `profile`, then using `compactClock_stripParameter` and,
respectively, `clock_negative_tail` or `clock_positive_tail`.

The same two clock lemmas give

```lean
∀ r ≤ -T, clock q r = movingBoundaryClock forward chordStart
∀ r, T + 1 ≤ r → clock q r = movingBoundaryClock forward chordStart
```

Both tails have the **starting** clock, including for the reverse round trip:

| Direction | One-way comparison clocks | Round-trip clocks |
| --- | --- | --- |
| `forward = true` | negative `0`, positive `1` | negative `0`, positive `0` |
| `forward = false` | negative `1`, positive `0` | negative `1`, positive `1` |

Thus `FullProductEndpointCaps W forward` and
`planarGaugePullbackCenter W forward` are the one-way comparison objects.
They must not be substituted for the round-trip objects. The appropriate
round-trip record is `SameEndFullProductEndpointCaps`, and its physical map is
`endpointClockPullback WB (clock q) (stripMap u.map)`.

The upper label is unchanged at every compactified source parameter; its
readback is the literal constant definition above. These seven data/label
readbacks and the two clock-tail readbacks are exactly the hypotheses
exposed by `SameEndFullProductCapCharts` and
`SmallSameEndFullProductCapCharts`.

## Exact cap and collar readback

Write `θ(t) := Real.smoothTransition t` and
`rEnd := movingBoundaryClock forward chordStart`. The round-trip cap is
literally

```lean
endpointShearedCap WB rEnd (stripChartCap ψ (stripMap u.map) a)
```

at a cut `a ≤ -T` or `T + 1 ≤ a`. Its centre side is the complete path

```lean
fun t => endpointShearedPath WB rEnd (originalEnd (chordParameter t)) t
```

composed with `θ`. This path generally has a nonconstant planar component
after straightening; all compact sphere coordinates are retained. Its
attaching side is exactly

```lean
fun t => endpointClockPullback WB (clock q) (stripMap u.map) (a, θ t)
```

by `endpointShearedCap_one_eq_clockPullback`. The same transverse flattening
appears on the raw cap and finite window. It must not be silently identified
with the unflattened parameter `t`.

The lower cap side lies on the fixed outgoing graph with the original
compact lower factor, and its upper side lies on the same original upper
support. Smoothness is full-product smoothness. The raw caps remain the
literal `stripChartCap` maps, so their radial constant portions are available
from the underlying `stripCapRadial` definition and
`stripChartCap_of_one_le`; the endpoint shear does not change that radial
flattening.

The pointwise pullback used by this cap implementation is

```lean
fun z => planarGaugeMotion WB (-((1 - z.2) * clock q z.1))
  (stripMap u.map z)
```

on the physical closed strip. The cap theorem establishes the endpoint
construction under the displayed exact tail equations. It does not by itself
establish that an arbitrary middle clock straightens an arbitrary middle
lower track.

### The separately adjoined collar is a different map

The inspected PR #71 collar snapshot is
[`b807c21675916ece7eb8d6f2e03dbcd56510074a`](https://github.com/gexahedron/unit-vector-flows-lean/tree/b807c21675916ece7eb8d6f2e03dbcd56510074a).
Its
[NativeContinuationBoundaryCollarSewing.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b807c21675916ece7eb8d6f2e03dbcd56510074a/JainFirst/Pairwise/NativeContinuationBoundaryCollarSewing.lean)
constructs `collaredSquare` by adjoining a band. The actual selected adapter
is `exists_selectedCollaredSquare`; the relative adapter uses the same
literal translated family above. These maps retain the complete original
`u` on their upper half and put the added band on their lower half.
`nativeCollar_atInput` and `nativeCollar_atOutput` describe the **added band's**
end paths. Together with the original full chords on the upper half, they
form the end paths of the sewn square.

That sewn square is not the pointwise gauge pullback used by the endpoint-cap
implementation. In particular, at a finite cut its lower half freezes the
compact coordinates at the original lower boundary point, whereas the
pointwise gauge pullback retains the original compact coordinates at each
transverse parameter. Even at a constant original chord, the two full end
paths have different transverse parametrizations. No equality between these
maps is asserted or inferred from the fact that their bottom and top labels
agree.

The inspected collar source proves continuity of the sewn square and
smoothness of the two physical pieces. It does not assert smoothness across
the joining seam. The present `EndpointCapAtPaths` record gives a globally
smooth cap for the pointwise pullback, so it cannot be used unchanged as a
smooth cap for that sewn square.

The remaining literal sewn-collar application must therefore either
construct caps for its actual finite-cut slices and complete end paths, with
the required seam flattening and area readbacks, or prove an appropriate
comparison with the pointwise pullback that retains every boundary/end path
and accounts for the area and relative-class change. A boundary-label
comparison alone does not provide this. This distinction applies already
to the one-way comparison as well as to the relative family; both broad
endpoint actions remain subject to that chosen-collar attachment.

A direct smooth construction to pursue is to adjoin the same
constant-end-clock band to each already constructed raw radial cap. Let
`C(r,t) := stripChartCap ψ (stripMap u.map) a (r,t)`, let `e` be the actual
constant end clock, and write `Φ_v := planarGaugeMotion WB v`. The proposed
formula is

```text
S_C(r,t) = Φ_{-e (1 - θ(2t))}(C(r, 2t - 1)),
R(t)     = (θ(2t) + θ(2t - 1)) / 2.
```

The raw cap already has constant transverse extensions outside `[0,1]`.
For `t ≤ 1/2`, its argument `2t-1` stays in the constant lower extension,
and the shear traces the added band. For `t ≥ 1/2`, `θ(2t)=1`, so the shear
vanishes and the formula reads the original raw cap. This expression is
smooth directly, since the raw cap and the displayed scalar functions are
smooth. It avoids inferring smoothness from the continuous piecewise seam.

The intended literal attaching readback is the PR #71 sewn finite-cut slice
at the explicit transverse reparametrization `R(t)`, and its centre readback
is the entire sewn endpoint path at the same `R(t)`. Both readbacks require
proof, including the compact coordinates; they are not consequences of
matching only the planar endpoints.

For the primitive `F` satisfying `F' = σ₁ - σ₀`, the proposed area identity is

```text
area(S_C) = area(C)
  + e * (F(Re C(1,0)) - F(Re C(0,0))).
```

The second term then tends to zero by the original full strip's lower-edge
endpoint convergence, and the first term is the already proved raw cap
limit. This would give caps for the actual sewn geometry and the desired
small correction without a cap-interior confinement premise. The formula,
its attaching/centre readbacks, and its area identity were the initial
**uncompiled proposed construction**. The additive implementation described
below now supplies source proofs of this construction; kernel acceptance is
still pending and the external sewn-collar attachment remains separate.

## Final selected small-cap entry points

Both entry points are in
`JainFirst.Pairwise.NativeCylindricalSelectedComparison`, implemented in
`JainFirst/Pairwise/NativeContinuationEndpointAreaSelected.lean`.

1. `selectedContinuation_smallEndpointCaps_of_originalPacketWeight` applies
   to the pointwise gauge straightening of each actual one-way selected
   comparison `K.family.data c`, in both directions. It returns one original chart pair before the area
   allowance, `c`, and every actual solution, plus the full-product caps and
   an eventual bound on the sum of their absolute sheared areas.
2. `selectedRoundTrip_smallEndpointCapCharts_of_originalPacketWeight`
   supplies `SmallSameEndFullProductCapCharts` at the same retained member,
   same packet weight, same full paths and original starting brane. The
   family specialization and actual-collar equality described above are
   the remaining integration tasks for the inspected relative producer.

For every positive allowance `η`, the conclusion is

```lean
∃ caps, ∃ N : ℕ, ∀ k ≥ N,
  |caps.negativeArea ... k| + |caps.positiveArea ... k| < η
```

The allowance is common to the required family. The exhausting cuts and
`N` may depend on the particular solution and neck. No uniform convergence
threshold in the entire solution space is asserted. Both raw cap areas
and the exact shear correction tend to zero; cap-area convergence is a
conclusion, with no cap-interior confinement assumption added.

The original packet witness remains an explicit input to both selected
entry points. This handoff neither reconstructs that witness nor changes its
weight. Acceptance of the implementation itself is recorded separately by
the strict Lean and actual-origin axiom audit, not by this integration note.


## Additive sewn-cap implementation follow-through

The proposed construction above is now implemented in three additive source
files, outside the initial gauge-cap validation snapshot:

| Source | Exact contribution |
| --- | --- |
| `JainFirst/Pairwise/NativeContinuationEndpointSewnCaps.lean` | `endpointSewnCap`, `endpointSewnPath` and `endpointSewnParameter`; global smoothness; equality of the lower branch with the literal full-product graph band; the native chart-cap lower transverse plateau; both full vertical readbacks at the same `R`; fixed lower and upper labels |
| `JainFirst/Pairwise/NativeContinuationEndpointSewnArea.lean` | Native full-product half-sewing area identity, the raw-area-plus-lower-edge-primitive formula, and area tending to zero at each actual original end |
| `JainFirst/Pairwise/NativeContinuationEndpointSewnSelected.lean` | Both sewn geometries and areas on the same retained `FullProductEndpointCaps` raw maps and cut sequences; the actual selected-packet small-area application in both comparison directions |

The final new selected entry point is
`selectedContinuation_smallSewnEndpointCaps_of_originalPacketWeight`.
It retains the original packet weight, datum, comparison family and complete
end maps. Its chart pair precedes the allowance `η > 0`, auxiliary parameter
and every solution. Its `FullProductEndpointCaps.SewnReadbacks` attaching
paths explicitly use `movingBoundaryClock forward (stripParameter cut)` at
the actual retained cut; the proof obtains equality to the constant end
clock from the same record's cut inequalities. The centre paths retain the
original full compactified endpoint maps. Both sides use exactly
`endpointSewnParameter`.

The sewn geometry and selected adapter have passed independent mathematical
source review. **Strict Lean compilation and exhaustive recursive-axiom
acceptance of the three-file extension are pending.** This note is not a
substitute for those checks.

The additional source does not import or apply PR #71's `collaredSquare` or
its selected/relative adapters. A final integration must still identify the
independently defined sewn slice and full end path with that literal chosen
collar, using the same `R` on the retained finite window. It must also attach
the all-neck result to the actual PR #67 `translatedData` family without
changing `Kfirst`, `Ksecond`, `bfirst`, `bsecond` or either full chord. The
finite-window reparametrization, relative-chain construction and class/Maslov
readbacks retain their own proof obligations. No broad endpoint, collar,
class or continuation-energy action is promoted by this source follow-through.

## Read-only peer refreshes on 7 December 2026

The earlier follow-up review inspected PR #71 at
[`ac5ae891675a773fdc23aac8650bb9e594b2b0ff`](https://github.com/gexahedron/unit-vector-flows-lean/tree/ac5ae891675a773fdc23aac8650bb9e594b2b0ff),
after the initial `b807c21675916ece7eb8d6f2e03dbcd56510074a` review above.
Its Selected, Relative and ActualArea source files were byte-identical to
the initially inspected versions. The Sewing change removed an unused model
notation and replaced deprecated conditional proof names; `collaredSquare`
and its literal original-half/band-half readbacks were unchanged. This
restores that historical source review without changing the earlier pins.

The current read-only refresh inspected PR #71 at
[`6087e4130ba0f4639341b97d268a16613ec421a6`](https://github.com/gexahedron/unit-vector-flows-lean/tree/6087e4130ba0f4639341b97d268a16613ec421a6).
All four source files in the table are byte-identical to the `ac5ae891` versions,
verified by their Git blob identifiers. PR #67 remains at
[`32eb0c811b2ddaf3abd924318d4231ed5cc285e0`](https://github.com/gexahedron/unit-vector-flows-lean/tree/32eb0c811b2ddaf3abd924318d4231ed5cc285e0).
Both pull requests were open drafts and unmerged when refreshed.

| Current pinned source | Unchanged exact interface |
| --- | --- |
| [NativeContinuationBoundaryCollarSelected.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/6087e4130ba0f4639341b97d268a16613ec421a6/JainFirst/Pairwise/NativeContinuationBoundaryCollarSelected.lean) | `exists_selectedCollaredSquare`: the entire same original `u.map` on `upperHalf`, the same `selectedCollar u` on `lowerHalf`, the fixed lower/upper labels, and both full original end paths on the upper half |
| [NativeContinuationBoundaryCollarRelative.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/6087e4130ba0f4639341b97d268a16613ec421a6/JainFirst/Pairwise/NativeContinuationBoundaryCollarRelative.lean) | `exists_relativeCollaredSquare (hT : 0 ≤ T)`: the same literal `translatedData Kfirst.family Ksecond.family bfirst bsecond T c`, full `u.map`, `relativeCollar u`, and original full chords |
| [NativeContinuationBoundaryCollarSewing.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/6087e4130ba0f4639341b97d268a16613ec421a6/JainFirst/Pairwise/NativeContinuationBoundaryCollarSewing.lean) | `collaredSquare` evaluates `adjoinedMap` at transverse coordinate `2 * t`; its lower half is the added native band and its upper half reads the entire original strip |
| [NativeContinuationBoundaryCollarActualArea.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/6087e4130ba0f4639341b97d268a16613ec421a6/JainFirst/Pairwise/NativeContinuationBoundaryCollarActualArea.lean) | `exists_uniform_actualRelativeCollar_area_bound`: one positive `B` precedes `p`, `b`, direction, both original selected families, `bfirst`, `bsecond`, every nonnegative neck, both relative parameters, the original strip, and all ordered finite cuts |

The source-interface comparison leaves the exact application map and tail
cuts `-T` and `T + 1` above unchanged. It introduces no executable acceptance
claim and does not change either endpoint action's status. In particular,
the following attachments remain **Open**:

1. Identify `endpointSewnPath` with the literal PR #71 complete sewn end
   paths and finite-cut slices, preserving all compact factors and the same
   `endpointSewnParameter` on the retained finite window.
2. Apply the universal same-endpoint gauge-cap theorem to the exact PR #67
   `translatedData Kfirst.family Ksecond.family bfirst bsecond T c` producer
   at every nonnegative neck, keeping both selected parameters, original
   chords, packet weight and previously chosen charts. Construction and
   application of the corresponding sewn same-endpoint family adapter also
   remain Open; the current sewn wrapper covers the selected comparison.
3. Construct the corresponding common-parameter finite-window relative
   chain and discharge its class/Maslov readbacks and the remaining
   continuation-energy obligations.

Exact-source strict compilation and recursive-axiom acceptance are recorded
separately. This addendum is a read-only producer handoff, with no executable
PR #67 or PR #71 attachment added.

## Relative producers now available on the inspected main snapshot

At the subsequent 7 December 2026 refresh, main snapshot
[`938722f773745c562fd25f3ca280dff44ff9bd80`](https://github.com/gexahedron/unit-vector-flows-lean/tree/938722f773745c562fd25f3ca280dff44ff9bd80)
contains the relative continuation Lean sources. Their source-only publication
was merged through [PR #79](https://github.com/gexahedron/unit-vector-flows-lean/pull/79),
merge `09787f1bfffad7086118b2d13235472c258265da`. PR #67 itself remains an open
draft at `32eb0c811b2ddaf3abd924318d4231ed5cc285e0`, retaining the separate
paper/contract/evidence integration. The earlier draft observations above
record their inspection times and are preserved.

Direct Git blob comparison at this main snapshot confirms that the four
producer files used by this handoff have exactly the previously inspected
`32eb0c811` bytes:

| Producer file in `JainFirst/Pairwise/` | Identical Git blob |
| --- | --- |
| `NativeRelativeContinuationMovingClock.lean` | `fbf22478034af35945f357b1381265a3558c3951` |
| `NativeRelativeContinuationMovingTracks.lean` | `c581bee957f9bff77cdb737319b006672359b42e` |
| `NativeRelativeContinuationMovingRelative.lean` | `5d6f7e84ec282f4962b2522ff47738cb36ae4ab7` |
| `NativeRelativeContinuationMovingRelativeGeometry.lean` | `6e1a3b5d474bea1a46b7508bab26de842dd51d10` |

Thus the literal `translatedData` producer, original selected choices,
two independent relative parameters, clock/track readbacks, exact tail cuts
and confinement interface specified above are available on this main
snapshot unchanged.

PR #71 was still an open, unmerged draft, now at
[`e0d830f7e963aa3d519de34ebb3746635088d342`](https://github.com/gexahedron/unit-vector-flows-lean/tree/e0d830f7e963aa3d519de34ebb3746635088d342).
Its Selected, Relative and Sewing files have the same blobs as at `6087e413`.
The ActualArea changes only expose the exact clock and lower-boundary
function equalities and set-membership definitions inside existing proofs;
its public statements and quantifier order are unchanged. This is a source
comparison, with no new executable acceptance asserted here.

The universal same-endpoint gauge-cap theorem still needs its exact-source
application to the now-available relative producer. Construction/application
of a sewn same-endpoint family adapter, the literal PR #71/common-parameter
finite-window attachment, and the relative-chain/class/Maslov/energy
obligations also remain **Open**. The implemented selected sewn wrapper
retains its stated comparison scope. Source availability changes none of
these endpoint proof obligations or action statuses.

## Subsequent peer status after the main `55af71be` integration

The next 7 December 2026 refresh follows main snapshot
[`55af71be04b820333c47a8c10f0c72a66b7f269b`](https://github.com/gexahedron/unit-vector-flows-lean/tree/55af71be04b820333c47a8c10f0c72a66b7f269b).
[PR #67](https://github.com/gexahedron/unit-vector-flows-lean/pull/67) is now
closed and marked merged, with unchanged head
`32eb0c811b2ddaf3abd924318d4231ed5cc285e0`. Its relative Lean sources were
already available through PR #79 as recorded above. The earlier open-draft
observations remain historical records; the PR's publication status does
not change the remaining endpoint applications described here.

PR #71 remains an open, unmerged draft at
[`4a123d4b8f1e76923cb3c3f0ee5a6cb98ba6cd92`](https://github.com/gexahedron/unit-vector-flows-lean/tree/4a123d4b8f1e76923cb3c3f0ee5a6cb98ba6cd92).
Direct Git blob comparison confirms that Selected, Relative, Sewing and
ActualArea are all byte-identical to their inspected `e0d830f7` versions.
Thus `exists_selectedCollaredSquare`, `exists_relativeCollaredSquare`,
`collaredSquare` and `exists_uniform_actualRelativeCollar_area_bound`
retain their exact original choices, complete path readbacks and quantifier
order.

All residual attachments above remain **Open**: the exact relative-producer
application of the universal gauge-cap theorem; construction/application of
the sewn same-endpoint family adapter; literal sewn-collar identification
with the common finite-window parameter; and the relative-chain,
class/Maslov and continuation-energy readbacks. The selected sewn wrapper
keeps its existing scope. This peer-source refresh introduces no new cap
artifact acceptance or action-status promotion.

## Final accepted endpoint-cap snapshot

The exact proof source
[`3f8e92f3e27edf3357334fc02b6495330cfaf463`](https://github.com/gexahedron/unit-vector-flows-lean/tree/3f8e92f3e27edf3357334fc02b6495330cfaf463),
checked in [run 47827148250](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47827148250),
is now accepted for all **18 fresh strict roots and 17 implementation
origins**. The durable [accepted build record](continuation-endpoint-caps-build.json)
and [mathematical referee report](continuation-endpoint-caps.referee.md) are
available. Earlier pending observations above record the preceding review
stages and are retained as history.

This acceptance covers the full-product raw and gauge-cap constructions,
the universal same-endpoint exact-tail gauge family, and the selected sewn
comparison caps with their proved area estimates. The universal gauge and
selected sewn scopes remain distinct. The exact relative-producer gauge
application, construction/application of the sewn same-endpoint family
adapter, literal PR #71 chosen-collar readbacks, common transverse
reparametrization of the finite sewn window, and the required
smooth/piecewise-smooth relative-chain, class/Maslov and continuation-energy
attachments all remain **Open**. Both original endpoint actions retain
their unchanged Open contracts.

## Contribution manifest and checkpoint handoff

The common build guidance added on main `2e9b485bfed31131c3cba6eda2264b34242fc771`
retains the existing branch-specific validation. The contribution manifest is
[`ci/lean/contributions/continuation-endpoint-caps-20261207-8a8b.json`](../../ci/lean/contributions/continuation-endpoint-caps-20261207-8a8b.json).
It names the primary endpoint-caps action and exactly the same 17 coupled
implementation roots plus `NativeContinuationEndpointCapsAudit`; the area
estimates are supporting results of this construction.

| Handoff field | Recorded value |
| --- | --- |
| Proof source | `3f8e92f3e27edf3357334fc02b6495330cfaf463` |
| Successful strict run / attempt | `47827148250` / `1` |
| Remaining failing owned root | None |
| Legacy checkpoint | [Artifact 16065025729](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47827148250/artifacts/16065025729) |
| Provider-recorded checkpoint ZIP SHA256 | `190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8` |
| Exporter-recorded checkpoint tar SHA256 | `eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef` |
| Checkpoint module count | `3202` |

The checkpoint entries above are **provider/exporter-authenticated progress
metadata**. The actual checkpoint archive must be verified before reuse,
together with compatibility of the source inputs, compiler, platform and
configuration. It uses the existing branch-specific native checkpoint format;
no conversion to the new common checkpoint format is claimed here.

The separate 28.8 MB proof-evidence archive has been fully verified and is
indexed by the accepted build record above. Its acceptance remains distinct
from checkpoint reuse. The universal gauge / selected sewn scopes and every
named residual attachment remain unchanged; both endpoint action contracts
remain Open.
