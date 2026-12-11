# Independent source review: actual equation predecessor adapter

## Verdict and pins

I found no mathematical blocker in the six-declaration adapter [EquationPredecessor.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/8fe928fb8d5f3c4af60ca1f82f15c13cd8fb09cf/JainFirst/Unconditional/ContinuationPhysicalPhase/EquationPredecessor.lean), Git blob `c9fad3b1d65e5f95948d5d417b330fa0110c534f`, at helper commit `8fe928fb8d5f3c4af60ca1f82f15c13cd8fb09cf`.

The review compares that staged source with:

- Integrated phase source `27ba0de606f228f6c3cf54d68ceb42bc26554dd7`, including PaperPhaseContract blob `0330a1279688175854fe663479e99337d02f78f4`.
- Its declared actual equation predecessor source `36b150cad95f67da2dd14a0b91942531d300764c`.

This is a source review across those exact pins. It does not claim that a combined integration tree has been built or accepted. The adapter is intentionally outside the ordinary phase roots until its real equation dependency is integrated.

Reviewer: `/root/paper_gap_audit`, 2026-12-09. I did not author the adapter. I did author some underlying analytic phase modules, so this is not independent final acceptance of those modules. The [JSON companion](equation-predecessor-8fe928fb.json) records the exact source blobs and acceptance limits.

## Exact native C1 projection

hasLocalGaugeNativeC1_to_nativeC0 accepts the actual upstream HasLocalGaugeNativeC1 for the supplied framed-section family W and supplied original G.

The proof unpacks the existing positive radius, neighborhood, openness, basepoint membership and original-region clause. It returns those same witnesses. It discards only the extra state-smoothness and uniform-state-C1 clauses. The remaining native continuity becomes exactly the owned HasLocalGaugeNativeC0 after unfolding the original gaugeNativeMap.

There is no new source-ball choice, gauge choice, frame choice or continuity argument at this projection step. The original source planes, weight and sourceEquiv remain the same.

The generic assumptions match the original upstream native-C1 declaration. ProperSpace for the model fibre supplies the completeness needed by the owned C0 predicate. No definite type-level mismatch was identified by reading, but actual elaboration remains a compiler obligation.

## Retained naturality and gauges

The compact adapter unpacks upstream CompactReadoutNatural into its natural base readout and literal factorization. It applies the existing clockIndependentDisplacementReadout_of_base theorem, whose hypotheses are exactly these two pieces.

The moving adapter uses the original FullFibreReadoutNatural law directly. It is the same three-equality law in the owned moving predecessor.

For both signs, hGauge a supplies an original G before hδ is specialized. The adapter returns that same G with the native C0 projection of hG hδ. The given retained T and all its original strip/chord/family arguments remain fixed.

I fetched Retained, EquationNativeContinuity, CompactSelection and FramesNaturality at the declared upstream pin. Their blobs are identical to the earlier source-interface pin used in the paper-contract review. This removes ambiguity about whether the adapter targets a later incompatible contract.

## All nine branches and the selected family

paperRetainedIsContinuous_phasePredecessor transfers each original paper branch pointwise, using the same T b. It covers the eight compact constructors and selectedMoving, including both signed breaking families within each retained value.

The selected output is explicitly indexed by:

```lean
continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem
```

Its certificate is exactly continuousRetainedPaperFrames_continuous applied to that same value. The final function passes this value and its translated certificate into paperPhaseContract.

This is the required same-selected-family attachment at source level. It does not assert that every arbitrary earlier retained selector satisfies the stronger equation certificate, and it does not choose a replacement family inside the adapter.

No phase covector, normalization, phase, slice conclusion, hFeatures assumption or independent comparison-continuity hypothesis is an adapter input. The output inherits the complete reviewed phase contract, including fixed intrinsic physical covector/phase, original whole-region pullback, nonzero/surjective/codimension-one conclusions and continuity through every same original native-C0 gauge.

## Six heads and remaining acceptance work

The explicit public declarations are:

1. hasLocalGaugeNativeC1_to_nativeC0
2. retainedCompactIsContinuous_phasePredecessor
3. retainedMovingIsContinuous_phasePredecessor
4. paperRetainedIsContinuous_phasePredecessor
5. equationRetainedPaperPhaseContract
6. nonempty_equationRetainedPaperPhaseContract

No compiler was run in this offline source review. No combined-root receipt or recursive axiom acceptance is claimed. The real equation dependency must be integrated at an immutable pin, then the adapter and full phase roots must be fresh-checked together. These six heads must also enter the exhaustive actual-origin/public-head/recursive axiom audit.

The underlying upstream continuity existence proofs are outside this adapter review. Their own compilation and acceptance remain required. The phase-slice output also does not certify the paper's separate translation-derivative, phase-orbit uniqueness, Fredholm, regularity or correction arguments.

No manuscript edit is recommended. The source now provides a direct adapter from the actual original equation certificate to the complete phase contract; execution and final integration evidence remain pending.
