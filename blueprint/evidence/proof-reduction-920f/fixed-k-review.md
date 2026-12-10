# Fixed-continuation recovery reduction; withdrawn index shortcut

Independent source/contract review at main `0a6fe2edc75fc4c4c397a22d053b926a1aa0ea87` (10 December 2026). This is a proposed proof-plan reduction using accepted source statements, not a new Lean build. The current graph is 697 actions, 82 Open and 11 Conditional. No source, active graph, claimed producer or existing evidence is modified by this review.

## Five proposed retirements

| Action | Status | Same-witness replacement |
|---|---|---|
| `continuation-maps--breaking-smooth-recovery` | Conditional | Original coherent-correction family; accepted universal `paperSmoothRecovery` and `FamilySmoothRecovery.recover_coherent_states` |
| `continuation-maps--breaking-physical-equation` | Open | Same coherent-correction family and its smooth recovery; original `FramedSectionAt` physical residual and generic classical-equation theorem |
| `continuation-maps--breaking-finite-energy` | Conditional | Same coherent-correction family; exact universal `paperFiniteEnergy` applied after the preceding two deductions |
| `continuation-maps--breaking-physical-jets` | Conditional | Same coherent-correction family; accepted `paperPhysicalJets`/`retainedPaperPhysicalJets` applied to exactly those regional zeros and native recoveries |
| `continuation-maps--breaking-energy-convergence` | Conditional | Same coherent-correction family; accepted original universal energy-limit theorem, with the pointwise equation supplied by the preceding deduction |

This removes 1 Open + 4 Conditional actions (five unfinished), not all of their analytic ancestors. The coherent correction producer, the labelled class addition, the actual index attachment, the chain-index identity AND the recovered-index-one action remain Open. No status is promoted. The earlier sixth candidate was withdrawn after an independent exact-label audit; see Section B.

## A. The original frame and state are retained

For each problem constructor, stored member, allowed breaking, and original R >= N, let W be the literal frame retained by the supplied coherent correction family C and let x be C's own regional zero. The universal frame types are `ContinuationBreakingFrames.FramedSectionAt` and `BreakingFrameFamily`. The original common positive weight, full chords, branes or moving tracks, physical tube, generally nonzero residual offset, phase and state function are fixed.

The coherent correction's closed-ball clause puts x in W.tube.region and its zero clause says W.sectionMap x = 0. No correction is reselected, and no solution-centred chart is substituted for W.

### Smoothness

`ContinuationSmoothRecovery.Paper.paperSmoothRecovery` is a universal theorem over every supplied `RetainedPaperFrames`, all nine `PaperContinuation` constructors and both signs. The accepted `FamilySmoothRecovery.recover_coherent_states` in Consumer.lean consumes exactly the original threshold, state function, regional membership and zero equality. It returns `RecoveredMap` for the SAME literal tube map. The type includes smoothness on the physical closed strip, complete compactified boundary labels (including corners), full outer chord identities, and uniform chord-time convergence at both ends. It does not assert smoothness at the infinite compactified endpoints.

The corresponding accepted theorem is already the full Conditional action, and every remaining hypothesis belongs to the single existing coherent-correction producer. Instantiating its universal state arguments introduces no independent analytic construction. The original `native-local-zeros` and `end-jets` source dependencies remain through the accepted theorem binding and the retained producer closure; they must not be silently lost from evidence metadata.

### Pointwise physical equation

This fixed-K application is exactly the same generic coefficient proof used by merged #274 for the more general H composition/end-breakings. The fixed-K frame is already supplied by the Proved uniform-frames action; here there is no moving external sigma adapter.

1. Apply `continuation_value_smooth_of_physicalSmooth` to the smooth literal tube map and the original inverse readout. Its coordinate value xi is smooth on the closed strip.
2. `mem_core_of_fullBoundedValue_contDiffOn`, at the original nonnegative weight and regional state, places the SAME x in the original core. The core representative and raw derivative are those of xi.
3. Rewrite W.sectionMap x = 0 by W.section_eq into the actual `spatialOffsetSection`, preserving its nonzero offset (only additive order changes).
4. Apply `SpatialStripTube.spatialOffsetSection_zero_classicalEquation_of_contDiffOn` in SpatialSpliceInteriorRealization.lean. This theorem is generic in principal and zeroth coefficients and has NO autonomous PairData hypothesis. It gives the coordinate classical equation pointwise at every open-strip point, using `Measure.eqOn_open_of_ae_eq` internally.
5. The original `principal_native`/`zeroth_native` identities and `frame_continuationResidual_eq_coefficients` identify that equation with W's frame applied to the native K residual of the literal tube map. Injectivity of the frame gives zero residual pointwise.

Alternatively, `ContinuationBreakingZeroReadback.sectionMap_eq_zero_iff_of_core` already gives the same residual zero almost everywhere; the original smoothness and open-support argument upgrade it. The classical-equation theorem explicitly avoids concealing that pointwise step.

No finite-energy assumption, native-strip premise, index equality, new frame, vanishing offset, autonomous replacement equation or new threshold occurs. The original Open action thus adds no further mathematical construction after its unchanged suppliers. Claim #144 / PR #146's source work is preserved and receives no unauthorized acceptance claim.

### Finite energy, jets and energy limit

`ContinuationFiniteEnergy.Paper.paperFiniteEnergy` quantifies over each supplied retained frame family, all nine original constructors and both signs. Its `OriginalPacketCylindricalWeight` input is the already retained original packet weight, not a new choice. It derives the original preglue L2 estimate using the same end-rate data and exact exterior translations, then transfers it through the retained weighted coordinate/readout to the same map. It requires smoothness and the pointwise K equation of that literal map, supplied above. It does not assume the energy conclusion.

The exact accepted `ContinuationJets.paperPhysicalJets` / `retainedPaperPhysicalJets` contract quantifies the original C states, regional zeros, exponential bound, original N, every cofinal real-neck sequence and both signed translations. Its only remaining predecessor properties are the same recovery, equation and finite energy just deduced. The target is full within-chart derivative convergence on every admissible compact subset of the closed strip. No neck derivative or parameter continuity is inferred.

The accepted `ContinuationEnergyConvergence` paper contract has exactly the original C and its same-map physical equation as unfinished suppliers. It constructs smooth recovery/finite energy internally and proves the real-neck energy limit, retaining the original weight, charts, endpoint maps and both breaking signs. Its proof uses weighted longitudinal L2 control and the original quadratic density; energy conservation is NOT inferred merely from smooth convergence on compact sets or finite energy.

These four Conditional actions therefore have no remaining independent selected-data adapter: they are already exact all-nine same-C applications. After the pointwise equation deduction is incorporated, their original consumers can invoke their accepted universal theorems directly from C. The source proofs, exact conditional hypothesis texts and accepted evidence must be archived with the removed records.

## B. Withdrawn: native recovered index from coefficient-class addition

**The proposed retirement of `continuation-maps--breaking-recovered-index-one` is not justified and is withdrawn.** The previous version of this review identified the original coefficient polygon class with the collared/capped class required by the chain-index identity. Those classes live in different labelled relative modules, and this identification is not supplied by the accepted sources inspected.

The coherent-class-addition action uses `ContinuationStrip.polygonClass`. For moving data this is the installed fixed coefficient class with the enlarged lower label `movingCoefficientLower`, allowing every planar profile while retaining the compact sphere factors. `ContinuationMovingCoefficientLabels/OriginalContract.lean`, `retainedK_originalClass`, identifies it with the original physical signed square in precisely that enlarged label.

By contrast `ContinuationCollaredClass/ActualTransverseCorrection.lean:129` defines `actualCollaredClass` in

    PolygonClass Target (stripLabels
      (cobordismFixedBoundaryLower W.outgoingProfile L) U).

Its lower label retains the outgoing planar graph. `ContinuationCollaredClass/SelectedClassApplication.lean:111` identifies the actual capped-window class with this collared class plus the two explicit end corrections. `ClassDifference.lean` cancels the corrections for matching full ends. These conclusions remain in the graph-labelled relative module; they do not reflect equality from the enlarged coefficient module.

The Open K chain-index identity explicitly needs the original compact relative class or the moving collared/capped relative-class difference. Applying coefficient-class addition first would require an additional theorem: either equality reflection for the label-enlargement map together with identification of the original physical square with the enlarged collared square, or a direct theorem that the geometric Maslov evaluation vanishes on the relevant kernel. No such accepted same-datum bridge was found after examining all `actualCollaredClass` references, the selected K and relative cap applications, the original coefficient readbacks, and the collared Maslov APIs.

Therefore `class_coeff(g)=class_coeff(w)+class_coeff(u)` does not, using the currently verified source contracts, justify the class equality needed in the chain-index formula. This is a missing adapter, not an already existing supplier. It must not be hidden under the existing class-addition producer, whose mathematical contract is unchanged.

Keep `continuation-maps--breaking-recovered-index-one` active at its original Open status, statement and analytic index-attachment route. The deduction would be mathematically useful if the exact bridge were independently constructed and accepted, but no reduction credit is taken now. This correction does not affect the five recovery deductions in Section A or the three additional Conditional deductions in the separate note.

### Dependency substitution for the retained five deductions

At each surviving consumer of the five recovery actions, recursively substitute their existing original prerequisites. The result retains `continuation-maps--breaking-coherent-corrections` and all of its original analytic ancestry. Bind the exact universal theorem sources in evidence metadata, preserving the original conditional hypothesis text and old records in history. Do not remove the recovered-index-one prerequisite from K breaking coverage.

## C. Explicit non-reductions

Do not remove the fixed-K index-zero single-level or index-one level-control actions by copying #274's H integer-budget argument: required compact-Q endpoints still need the exact original SectionRealized derivative/index comparison for their autonomous lower bounds. The known cylindrical and base index theorems do not discharge that adapter.

Do not use the K chain-index identity as if it were already proved. Its full original contract is an unchanged Open supplier. Its collared/capped class input is not the enlarged coefficient class; the recovered-index action remains required absent the bridge described in Section B.

Do not delete `continuation-maps--one-dimensional-compactification` solely because its direct needs array contains breaking-coverage. FaceCollars also needs full native locally-real charts, Lindelof/separability, interior convergence equivalence, uniqueness and sequential compactness, with finite actual faces. The current accepted sources may suffice, but a full exact-input audit is required and is not certified by this report.

Native continuity, small-value uniqueness, phase normalization, slice inverse, the coherent correction construction, label-class surgery, full global chain-index attachment and coverage all remain required unless separately reviewed.

## Source identity checks

The five generic equation sources have byte-identical hashes to #274's independent accepted review at current main:

- SpatialSpliceInteriorRealization.lean: a15588b2bea90bc49d67efbba14d6ccc5f5b3b35c7a787fe0d296a8a03a4e812
- ContinuationBreakingFrames/Restored.lean: 19df4ecf4166be8ee4665e7de7d646772e1d966a239697529016a0ab71826d05
- ContinuationBreakingZeroReadback/Generic.lean: f3495ebfc3fa6ec3eac545e40ec10420b3b36083861534fcfde57f49a78b9253
- NativeSelectedContinuationZeroChartsReconstruction.lean: 6216f8598cfb42da442cc57cc5338c591b8197823282fa5de267767a4a2c2d7a
- SpatialStripClassicalEquation.lean: b98641f0106628dc52cff30d8b215640b96a731926027e3179069fc2525e6187

Additional read source hashes:

- ContinuationSmoothRecovery/Consumer.lean: 0865e6715b6046eac832c2b7dfae96cc887db9239293e630a11e6e6760cd346b
- ContinuationSmoothRecovery/Paper.lean: ebd3af3a2e75cbd09cbdfc0f780eed013b8daa67ccecf9b6b459ccaa91f13377
- ContinuationFiniteEnergy/Paper.lean: 695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71
- ContinuationJets/Paper.lean: c849bfec7ab50972476c90d194fc145f8dee15edb3bb1d0027176a64d134522f
- ContinuationEnergyConvergence/Paper.lean: 05bc58ad450b603390c4b614b7d421bceb5dff6ce2d5d4e17a66be2a82708d2b
- NativeSelectedContinuationRegularityData.lean: a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507

The relevant historical exact acceptance records are already linked in each current Conditional node: smooth-recovery-20261209-bfe9, continuation-finite-energy-4210, continuation-physical-jets-application-a822 and continuation-energy-convergence-5b52/accepted-d1fe. This review reads their current mathematical source contracts and does not substitute for their recorded compiler provenance or claim to rerun compilation.
