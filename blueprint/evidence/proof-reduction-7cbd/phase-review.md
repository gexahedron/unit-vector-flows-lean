# Retire the duplicate conditional phase action without losing its premise

Source reviewed: `08cf884729a8d1e4b99545643f33a60d35bae685`.

## Proposed reduction and its limit

Retire `continuation-maps--breaking-phase-slice`, currently Conditional, as the direct application of the already accepted `paperPhaseContract` to the same arbitrary original retained frame value and the equation predecessor's existing certificate. Preserve the exact old `conditionalOn` certificate as part of the retained equation-continuity interface. It is copied verbatim in `phase-inherited-certificate.json`.

The Open construction of that certificate stays Open. Do not mark the equation producer proved, use a separately selected `continuousRetainedPaperFrames`, or declare an equality with an earlier choice. The complete generic phase conclusion is already accepted for every supplied original value. The proof below requires only projections, one accepted readout-law transfer, and a nine-way case distinction.

## Exact input and output types

`ContinuationPhysicalPhase/PaperPhaseContract.lean` defines `PaperPhasePredecessor` at line 529, `PaperPhaseContract` at line 549, `paperPhaseContract` at line 570, and `nonempty_paperPhaseContract` at line 601. Both predecessor and output are indexed by the exact value

```
T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem
```

Their nine cases coincide: eight compact problem constructors and the selected-moving constructor. Both compact and moving subcontracts quantify over every original stored member and both breaking signs. Nonstationarity of the autonomous component is only used at the original phase conclusion; it is available for the allowed nonstationary breakings, not newly assumed of arbitrary strips.

The output `OriginalPhysicalPhaseSlice` contains the same original full-radius reference tube, one normalized smooth covector compactly supported in the open strip, an open physical phase domain with continuous phase, nonzero and surjective original-source functionals, closed codimension-one kernels, the exact signed whole-region physical pullback, and continuity through every same original gauge satisfying its native C0 contract. No radius change or source replacement is hidden in the output. Its later-ray inclusion merely raises the original threshold.

## Exact input derivation, for any supplied T

Take the original certificate `PaperRetainedIsContinuous ... problem T`, as already explicitly required by the Conditional action. Unfold its case distinction, not its selected-frame constructor. The binding is to T, not to any newly chosen canonical family.

For each compact breaking family S, `RetainedCompactIsContinuous` in `ContinuationEquationContinuity/Retained.lean` supplies:

1. `CompactReadoutNatural S.coefficients`, outside the base-neck quantifier;
2. for each base a, an original `ContinuousWeightedSourceGaugeFamily` G on S's literal planes, with `HasLocalGaugeNativeC1` for every proof of nonnegative δ.

`CompactReadoutNatural` in `CompactSelection.lean` is exactly the existential data

```
∃ baseReadout,
  FullFibreReadoutNatural baseReadout ∧
  ∀ f v, S.coefficients.readout (f,v) = baseReadout (f.2,v).
```

Feed that same base, law and equality to the accepted `ContinuationPhysicalPhase.clockIndependentDisplacementReadout_of_base` in `Readout.lean`. This is precisely the `ClockIndependentDisplacementReadout` field of `RetainedCompactPhasePredecessor`. It applies on the whole fibre, including nonzero states, and it does not choose another tube.

For each moving breaking family S, `RetainedMovingIsContinuous` supplies `FullFibreReadoutNatural S.baseReadout`. The readout equality written out in `RetainedMovingPhasePredecessor` is literally that definition: equality of time, original physical centre, and physical displacement implies equality of full nonlinear readout. There is no clock or frame-identification adapter in this branch.

For either branch and every base a, keep the exact G from the predecessor. Apply accepted

```
ContinuationCoherentCorrections.originalNativeC0_of_originalC1
```

in `PhaseContinuity.lean` to the original family `fun R => S.frames R R.property`, G, and the original hδ. The result is `HasLocalGaugeNativeC0` for the same family and gauge, with the same positive radius, base neighborhood, whole ball-to-region inclusion and native compactified-map continuity. Assembling these witnesses is exactly `HasOriginalNativeGauges`, hence exactly the remaining phase-predecessor field.

Apply `paperPhaseContract ... problem T` to that derived certificate. Its own case distinction constructs phases within T. The eight compact cases are identical applications; the selected-moving case is the moving application. No constructor from `EquationPredecessor.lean` and no proof relating different selectors is needed.

## The certificate that must remain explicit

The old phase `conditionalOn` statement explicitly binds `PaperRetainedIsContinuous` on the same T. Preserve it in full, verbatim, as the retained equation-interface clause. In particular, `HasLocalGaugeNativeC1` in `EquationNativeContinuity.lean:134` includes:

- continuity of the actual `equationJetBackground`;
- continuity of the original section offset;
- the original weighted source gauge;
- a positive fixed-source-ball radius and open base neighborhood;
- ball-to-original-region inclusion;
- original section smoothness and uniform C1 continuity on that ball;
- native compactified-map continuity on the same product neighborhood.

The first two coefficient clauses are also needed by the separately reviewed coherent-correction continuity argument at arbitrary regional zeros. Replacing the whole certificate by informal continuity on an unspecified local ball would weaken the retained interface and invalidate that argument. This is inheritance of an existing unmet premise, not a new task or a new estimate.

Suggested minimal metadata wording for the surviving equation node:

> Retain the original same-family `PaperRetainedIsContinuous` certificate explicitly required by the retired phase action, including its whole-fibre readout law and the full `HasLocalGaugeNativeC1` certificate on the same original weighted source gauges. The exact inherited clause is preserved in the reduction evidence. The accepted `clockIndependentDisplacementReadout_of_base`, `originalNativeC0_of_originalC1`, and `paperPhaseContract` directly construct the phase slice for this same supplied value; no frame selector is replaced.

The full verbatim old clause should remain in evidence, linked by that statement. Rewire every former phase consumer to `continuation-maps--breaking-equation-continuity`, preserving other existing prerequisites. The phase output can be selected once as the explicit `paperPhaseContract ... T h` value and threaded through inverse, correction and subsequent consumers.

## Source acceptance and adapter cost

The existing phase node already records the complete accepted generic phase deduction at source `22ae26adfe77c13985f3ca9af270aec517201d19`, with primary acceptance preserved in `blueprint/evidence/continuation-physical-phase-20261209-0b33/acceptance/primary-publication-archive-preservation-d053b6bc-20261210.json`. Its separately compiled integration at `e781f88e356706c1aa09a6e30b2601e0ef811de2` gives an additional cross-check of this exact projection, but the argument above does not treat the integration-only selected-family wrapper as accepted main code.

The generic native C1-to-C0 projection is an explicitly accepted public head in `ContinuationCoherentCorrections/CoreAudit440d.lean:107`; the whole core was freshly accepted in run `48493913706` against source `38f9153fffc2ad1f5c39b376f2f6cd034ae5d32f`/implementation `534daa4cb0c2d53408b2973c7d3ee602b949f187`. It has no new analytic premise.

Remaining glue consists of unpacking the two signs, the stored member index and nine constructors, then assembling existing conjunctions/existentials. No native estimate, finite-carrier theorem, source norm equivalence, inverse construction, phase-normalization theorem, or changed selector is required. This is a proof-plan direct consequence, not a claim that a new adapter source has been compiled.

Independent review: the external-reuse reviewer checked the exact compact and moving readout-law definitions, the native C1 certificate and its explicit old conditional binding, and found this retirement valid provided the full certificate is preserved verbatim.
