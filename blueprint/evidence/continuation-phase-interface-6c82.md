# Continuation phase interface review

## Scope and result

Source review for session `6c82d078fe7b`, 9 December 2026, of the original action
`continuation-maps--breaking-phase-slice`. The temporary claim was released so
the existing continuation equation-continuity work can retain the necessary
common frame interface before this action is resumed. This note does not close
or weaken the action and does not change any peer mathematical source.

The original action requires a physical phase of the nonstationary autonomous
endpoint component, fixed before the neck length, whose pullback on the entire
original restored coordinate region is a nonzero continuous linear functional
on the original weighted source. Its kernel must be closed of codimension one,
and the functional must vary continuously in dual norm under the same local
source gauges as the equation.

The published frame records retain the centre and the derivative of their
nonlinear readout, but do not retain the full fibre naturality law used to
identify that fixed physical phase at different neck lengths. This is a
missing Lean interface property, rather than an identified error in the
manuscript. The actual constructive tube recipe has the requisite form.

## Inspected source and exact missing property

The inspected source is the `259c35ea9561069264d686e0715276322c412520`
main snapshot, with these relevant files:

- `JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean`:
  `FixedCoefficients`, `FramedSectionAt`, and `BreakingFrameFamily` retain the
  fixed readout, the original radius, true feature values, actual spatial tube,
  original source and restored physical section.
- `JainFirst/Unconditional/ContinuationBreakingFrames/Assembly.lean`:
  `NegativeCompactFrames` and `PositiveCompactFrames` retain
  `readout_centre`, `features_eq`, fixed endpoint transports, and the exterior
  frame identities. The latter identify the frame with the endpoint transport
  multiplied by a constant rotation that can depend on the neck length.
- `JainFirst/Unconditional/ContinuationBreakingFrames/MovingAssembly.lean`:
  the moving versions retain `baseReadout_centre`, `features_eq`, and
  `readout_eq` expressing the actual planar physical gauge. They likewise do
  not retain full fibre naturality of the base readout.
- `JainFirst/Unconditional/ContinuationBreakingFrames/Paper.lean`:
  `retainedPaperFrames` chooses an inhabitant of these admissible types. A
  stronger property hidden inside a proof of their nonemptiness is not a
  property of that arbitrary chosen inhabitant.

Equality of the centre and fibre derivative does not imply equality of the
nonlinear chart on its whole ball. In particular, a nonlinear coordinate
change fixing zero and its derivative can preserve those two conditions while
altering finite coordinate values. This observation explains why an argument
using only `readout_centre` cannot justify the required literal linear phase
pullback. It is not a compiled counterexample to the full frame records, nor
a claim that the actual constructed tubes fail the desired conclusion.

## Constructive recipe and proposed retained contract

`JainFirst/Unconditional/ContinuationBreakingFrames/UniformTube.lean`, in
`exists_uniformCompactNativeTube`, constructs its readout as

```lean
F := ρ ∘ cobordismFixedBoundaryAmbientTube ρ₀ ρ₁
```

`cobordismFixedBoundaryAmbientTube` is defined in
`JainFirst/Pairwise/CobordismFixedBoundaryRetraction.lean`. Its frame enters
through the physical ambient displacement. The relevant naturality law to
retain is therefore:

> At the same transverse coordinate and ambient centre, if two frame/vector
> pairs have the same ambient displacement, then their nonlinear readouts
> agree throughout the retained fibre domain.

In symbols, with the original ambient retractions fixed,

\[
A v=B w\quad\Longrightarrow\quad
F((t,p,A),v)=F((t,p,B),w).
\]

The compact coefficient readout should additionally retain its independence
from the bounded longitudinal clock. The moving version should retain the
same law for its base readout, transported through the original
`continuationPhysicalReadout` and the actual endpoint planar gauges. The
equalities must cover the original admitted coordinate region, not merely
the derivative at zero or a new smaller ball.

This contract can be proved from the explicit recipe in an additive support
module and propagated through stronger existence statements for the uniform
tubes, framed sections, and compact/moving frame families. It must then be
retained by the common selection itself.

## Coordination and continuation of the proof

The equation-continuity action already owns the single reselection of
`retainedPaperFrames` to a neck-continuous admissible family. Coordinate the
additional naturality property with that selection. Do not select an
independent phase frame family or silently assert the hidden constructive
property for an arbitrary existing inhabitant. Merely adding naturality as
an external premise would leave the original construction open.

After that interface is retained, the phase construction can reuse:

- `exists_normalized_componentPhaseTest` in
  `NativeOrdinaryPhysicalPhaseSlicesTest.lean` for a fixed compact test
  normalized against the genuine longitudinal derivative;
- `physicalPhase_pullback_of_twisted_plateau` in
  `NativeOrdinaryPhysicalPhaseSlicesPhysical.lean` for the whole-region
  physical pullback;
- `InteriorPhaseTest.sourceFunctional` and the compact interior test-state
  construction in `NativeTrinePhysicalPhaseSlicesIndependence.lean` for a
  one-dimensional right inverse and codimension-one kernel;
- `continuous_pulled_literalPhaseFunctional` in
  `NativeOrdinaryPhysicalPhaseSlicesAmbient.lean` for dual-norm continuity
  under the exact equation gauges.

A fixed reference neck beyond the test-support window supplies a convenient
endpoint tube: translate that member's tube back to the original endpoint
component, and compare every later member with it by naturality and the
actual constant fibre alignments. The endpoint nonstationarity must be
obtained from the allowed breaking, since the broader preglue API also
allows stationary endpoint strips. All original data, full endpoints,
positive weight, radius, and selected family remain fixed.

No manuscript edit is proposed. No compiler acceptance, formal
counterexample, phase-slice theorem, inverse theorem, or blueprint status
promotion is claimed by this source review.
