# Exact moving completed-zero smoothness

Status: complete source draft, uncompiled, outside the active implementation
manifest. Independent source review has been requested. No mathematical
acceptance, fresh axiom audit or native-atlas completion is claimed.

Source: `NativeRelativeContinuationSectionMovingRegularity.lean`.
SHA-256: `4fa44a9a15cdcf9ee8fc89d5df0352e141680c67a625f8d6bd3c58a4df685016`.

## Retained witness interface

Namespace:
`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference`.

The new construction-time record is

```lean
RetainedMovingSectionCoefficients hQ W s p b
  Kplus Kminus bplus bminus p₀ u C Ψ L
```

Here `C` is the original `RetainedMovingReferenceReadout`, not a new tube.
`Ψ` and `L` are the original section and its actual state linearization.
The record retains the complete finite `principal` and `zeroth` maps on
`Parameter × (ReferenceJet RD × Fibre)`, their joint smoothness on the
original domain/ball, and their exact identities with the native principal
and zeroth coefficients throughout the original local neck neighborhood.
Its `section_eq` and `linearization_eq` identify the literal
`spatialRelativeSection` and `spatialLinearization` built from those same
maps, at the original weight, background, domain, radius and reference
parameter. The cutoff stays `|p₀.1| + 3`.

`RetainedMovingSectionCoefficients.ofCoefficients` consumes the already
chosen `G`, `F`, `hG`, `hF`, `hGn`, `hFn` from
`moving_coefficients_of_retained_readout`. It stores those witnesses and
proves both equalities by `rfl`. It performs no choice and assumes no weak
equation, regularity, energy or native solution for the moved centre.

The currently exported outer `RetainedMovingNativeSectionAt` existential
forgets these coefficient witnesses and their literal equalities. This
draft does **not** infer the new attachment for an arbitrary erased witness
or equate independently chosen sections. Integration must retain it while
the original construction still has its actual `G/F/Ψ/L` in scope, or prove
an equivalently strengthened construction statement. That is an interface
obligation, not a new analytic assumption or a paper mismatch.

## Exact completed-zero conclusion

The final theorem is

```lean
RetainedMovingSectionCoefficients.completed_zero_smooth_closedStrip
```

For the displayed attachment `A`, its additional premises are exactly

```lean
hδ    : 0 ≤ δ
hv    : v ∈ C.tube.region
q     : ℝ × (HilbertParameters × HilbertParameters)
hq    : q ∈ movingNeckNeighborhood p₀.1
hZero : Ψ (v, q) = 0
```

It proves

```lean
ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Model ∞
  (stripMap ((relativeMovingTube WB forward C.tube p₀.1 q.1).map v))
  Floer.closedStrip
```

The state is arbitrary in the completed regional chart; there is no
smooth-core premise. The construction retains the full original input and
output `HamiltonianChord` paths, original `translatedData`, original
weight, state completion, coordinate reader, physical map, tube and inverse
frame. `L` is retained as the index of the exact attachment; smoothness does
not require a new linearization or a Fredholm hypothesis.

## Suppliers and mathematical mechanism

1. `A.section_eq`, the exact reference centre `C.map_zero`, and the existing
   common-tail freeze yield the already established native weak equation
   for `v` at `q`. The moving centre is not asserted to solve that datum.
2. The same completed coordinate has its existing `L⁴` representative and
   weak derivative at nonnegative original weight. The exact G/F identities
   convert the equation to `IsWeakCauchyRiemannOn` with forcing `-F`.
3. `C.feature_smooth` and `C.background_jet` prove closed-strip smoothness
   of the actual background via the within first derivative. This is
   derived, not assumed.
4. The native principal squares to `-1` because it is conjugate through
   the actual tube frame to the original almost-complex structure.
   `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn` gives interior coordinate
   smoothness; the same tube gives physical interior smoothness.
5. The exact lower clock is
   `compactClock forward q.1 (stripParameter r) - compactClock forward 0 (stripParameter r)`.
   The track uses the original identity-neck lower embedding acted on by
   `planarGaugeMotion WB`. Smoothness comes from the existing joint clock
   theorem and `movingTrackGraph_isSmoothEmbedding`.
6. The complete brane equality
   `retainedReferenceLowerGauge_eq_actualLower` identifies each Lagrangian
   slice and its exact support. `C.relativeTube_sides` gives trace
   membership for the same completed state. The upper side uses the
   unchanged `upperEmbedding` and its existing Lagrangian proof.
7. The existing generic track-edge and fixed-edge bootstraps, together
   with the interior, cover the closed strip. The lower side is `false`
   at time zero; the upper side is `true` at time one, with its required
   negative real-axis orientation retained.

The generic first three theorems in the file expose this argument without
any section or centre hypothesis once the native weak equation is known.
They do not introduce a `FramedSectionAt`.

## Remaining obligations after this source draft

- Compile and independently audit this draft and its additional dependency
  roots; source review is insufficient for formal acceptance.
- Retain the construction-time coefficient attachment in the eventual
  selected section output.
- Use the actual moving readout and generic coordinate inverse to recover
  closed-strip smoothness of the same coordinate, then the same core and
  literal equation. That composition is deliberately separate.
- For finite energy, the anchored transfer requires `0 < δ`; this draft
  uses only `0 ≤ δ`. At the actual selected application, positivity must
  come from the original spectral-weight certificate at an existing full
  input/output chord. The unchanged full paths have smoothness proofs
  `input.property.2.2.1` and `output.property.2.2.1`.
- Finite energy then uses the separate same-centre L² transfer and J-only
  density estimate drafts. This file makes no energy assertion.
- Native-to-weighted coverage and the joint local zero homeomorphism
  remain separate. The original parameter-sections action stays Open.

## Import boundary

The exact import analysis is in
`moving-regularity-draft-import-review.json` and reuses the repository's
existing Lean import-header parser.

The project closure contains 2476 modules: 2456 exact source matches in
the authenticated inherited cohort, 11 current owned implementation roots
awaiting the next strict run, and nine additional source modules absent
from that selected cohort:

- `NativeSelectedContinuationSectionNativeZero`
- `NativeSelectedContinuationSectionSelectedTangents`
- `NativeSelectedContinuationZeroChartsInterior`
- `NativeSelectedContinuationZeroChartsFixedBoundary`
- `NativeSelectedContinuationZeroChartsMovingTrack`
- `NativeSelectedContinuationZeroChartsTrackAdapted`
- `NativeSelectedContinuationZeroChartsTrackBootstrap`
- `NativeSelectedContinuationZeroChartsTrackForcing`
- `NativeSelectedContinuationZeroChartsWeakTrack`

No inherited source mismatch, missing project source or new direct
external boundary was found. No compiler call or active manifest edit was
made for this draft.
