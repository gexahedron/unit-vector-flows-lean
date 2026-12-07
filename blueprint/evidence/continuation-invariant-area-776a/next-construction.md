# Next construction: compare the same capped windows across late cuts

**Status: proposed, unproved, and unclaimed.** This is a handoff, not part of
the invariant-area implementation or its acceptance. The parent action
`cylindrical-continuation-energy--class-identification` remains open.

## Smallest useful next theorem

Fix one literal `FullProductEndpointCaps` or
`SameEndFullProductEndpointCaps` record, its `SewnReadbacks`, the original
strip, both original charts, clock, labels and cut sequences. Retain the
centered linear-boundary chart geometry of those **same** charts as described
below. Prove:

```text
there exists N such that, for every j >= N and k >= N,
  (caps.cappedWindow ... j).polygonClass
    = (caps.cappedWindow ... k).polygonClass.
```

The omitted arguments are precisely the already supplied physical-clock,
lower-track and upper-track readbacks. No new caps, datum, packet weight,
chart or sequence is selected. `N` can depend on the solution. The charts
must keep their original earlier quantifier position.

The initial target should be **eventual** independence. Smoothness and seam
readbacks at isolated early cuts do not alone establish the geometry along
every intervening cut.

## Geometry that must remain attached to the original charts

For each retained `psiMinus` and `psiPlus`, keep:

- The original raw end is a constant point `x`, with `x` in the chart source
  and chart value zero.
- A positive radius whose ball around zero lies in the chart target.
- The original lower and upper labels are carried, on the chart source, to
  the two specified linear subspaces (`IsImage` for both labels).
- The clock and raw lower label are exactly their original end values on
  the relevant complete physical tail; the upper label is unchanged.
- Beyond one physical threshold, **every** slice of the same strip lies in
  the chart source and its coordinate values have norm below that radius,
  uniformly over the closed transverse interval.

The current cap records in
`NativeContinuationEndpointCapsApplication.lean` and
`NativeContinuationEndpointCapsFamilyApplication.lean` retain the actual
charts as parameters, literal radial maps, exhausting cuts, cut inequalities,
smoothness, boundary readbacks and area limits. They do **not** export the
chart-center/source proof, a target ball, both `IsImage` statements, or
uniform confinement of the entire intervening tail. These facts must not be
inferred merely from the discrete `negative_raw` and `positive_raw` fields.

The existing `ZeroHEndRateWitness` in
`Unconditional/ContinuationWeight/ZeroHEndRates.lean` already contains
`psi`, `hx`, `hcenter`, `r`, `hr`, `hball`, `hside₀` and `hside₁` (the Lean
chart field is spelled `ψ`). The producer
`selectedContinuation_endpointCapCharts_of_actualRates` in
`NativeContinuationEndpointCapsSelected.lean` chooses these witnesses before
the continuation parameter and solution, then exports their charts.
Its original-packet-weight specialization, and
`selectedRoundTrip_fullEndpointCapCharts_of_originalPacketWeight` in
`NativeContinuationEndpointCapsFamilyApplication.lean`, provide the relevant
selected-family starting points. Add a stronger joint handoff at that same
choice, or explicitly retain witness-to-chart equalities. Choosing a second
independent witness is insufficient to identify an already retained chart.

`ContinuationStrip.eventually_chart_small_atOutput` and
`ContinuationStrip.eventually_chart_small_atInput` in
`ContinuationChartCaps.lean` derive complete-tail confinement from the
continuous native compactification and those same centered charts. Apply
them with half the available radius. The record's `negative_tendsto` and
`positive_tendsto` then put all sufficiently late retained cuts in those
tails. No new energy-decay estimate is needed for this topological step.
The one-way clock has its existing exact plateaus; the relative clock uses
`compactClock_negative_tail` and `compactClock_positive_tail` in
`NativeContinuationEndpointRelativeCaps.lean`, with thresholds `-T` and
`T + 1`, including `T = 0`.

## Concrete fixed-full-path comparison

For two retained late indices, interpolate only the physical cuts:

```text
a(tau) = (1 - tau) * negativeCut(j) + tau * negativeCut(k)
b(tau) = (1 - tau) * positiveCut(j) + tau * positiveCut(k).
```

The tail half-lines are convex, so every intermediate slice remains in the
same chart-controlled tail. Use the actual formulas for the negative radial
cap at `a(tau)`, `actualSewnWindow` at `a(tau), b(tau)`, and the positive
radial cap at `b(tau)`, with the latter traversed backwards. Glue them at
fixed longitudinal subdivisions to make one continuous square homotopy.
Continuity follows from the original map and chart inverse on the retained
target ball; the radial coordinate stays in that ball. The two linear
boundary subspaces preserve the raw labels, and the same endpoint sewing
converts them to the original fixed branes.

Keep `endpointSewnParameter` **fixed throughout this homotopy**. The full
left and right paths are then the original cap-centre paths from
`FullProductEndpointCaps.cappedWindow_centres` or its same-end counterpart,
in `NativeContinuationEndpointActualChainApplication.lean`, pointwise and
independently of `tau`; they can be nonconstant. The exact seam formulas are
already in `NativeContinuationEndpointActualCaps.lean`.

Use the existing APIs:

1. `signedSquareClass_length_reverse` in `Floer/SignedSquareReflection.lean`
   for the sign of the reversed positive cap.
2. `signedSquareClass_path_trans` in `Floer/SignedSquareHomotopy.lean`, twice,
   to identify the concatenated square with the literal three-piece class.
3. `signedSquareClass_eq_of_fixed_end_homotopy` in that same file to compare
   the two concatenated squares, after constructing the homotopy and all
   four boundary readbacks explicitly.

## Separate later obligation: the original whole-strip class

Eventual cut independence does not identify this eventual class with the
original collared continuation class. That needs a further comparison with
the whole compactified strip, retaining its full end paths. The raw
constant-end construction
`labelledHomotopic_stripCapsJoin_compactStripSquare` in
`StripEnergyClassFinalHomotopy.lean`, and its use in
`ContinuationStrip.exists_capped_representatives` in
`Pairwise/ContinuationNativeCappedClass.lean`, provide an existing model for
moving cutoffs to infinity under whole-tail confinement. Their hypotheses
do not directly describe the moving-boundary strip with its nonconstant
sewn ends.

In particular, `actualSewnSquareHomotopy` varies the transverse
parametrization of the full vertical paths. It is not a fixed-full-path
homotopy. Comparing to the unflattened original collar therefore still
requires either an explicit comparison preserving its chosen complete
paths or the corresponding end-path correction chains. Equality of labels,
equality of numerical areas, or the new invariant-area formula does not
replace that construction.
