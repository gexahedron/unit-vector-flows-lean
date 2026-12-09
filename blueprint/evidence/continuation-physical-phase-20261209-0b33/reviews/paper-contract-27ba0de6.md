# Independent source review: complete paper physical phase contract

## Verdict and exact source

At integrated source commit `27ba0de606f228f6c3cf54d68ceb42bc26554dd7`, the complete output and predecessor in [PaperPhaseContract.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/27ba0de606f228f6c3cf54d68ceb42bc26554dd7/JainFirst/Unconditional/ContinuationPhysicalPhase/PaperPhaseContract.lean) satisfy the recorded mathematical phase-slice contract at source level. I found no mathematical blocker or new manuscript mismatch.

The file has Git blob `0330a1279688175854fe663479e99337d02f78f4`. Its bytes are identical to the initially requested helper source at `18c04a459a557c00db3907c918d2815f21bd31e3`. The integrated contribution manifest contains 33 implementation roots. The reviewed file writes 17 explicit public declarations and defines three records whose constructors must also be included in the public-origin audit.

**This review does not certify compilation or close the blueprint action.** The final construction is a substantive reduction to the original equation predecessor. The exact upstream attachment to a selected retained family, complete fresh compiler checks and recursive axiom/origin checks remain separate acceptance obligations.

Reviewer: `/root/paper_gap_audit`, 2026-12-09. I did not author PaperPhaseContract. I did author underlying analytic modules, including ComponentDerivative, ReferenceFrame, ReferenceCovector, ReferenceComponentTest and CompactReference. This is a non-author review of the final output record, its assumptions, aggregation and quantifier order. It is not independent final acceptance of my own underlying proofs.

The [companion JSON record](paper-contract-27ba0de6.json) contains exact primary and supporting blobs, the upstream comparison pin, reviewed assertions and limits. PaperReferences, Readout, NativeContract, NativeParameterPullback, CompactNativeContinuity, MovingNativeContinuity and ReferencePhase were read at the integrated pin and match the previously inspected supporting blobs. This review is therefore pinned to the integrated source graph, rather than treating the helper branch as a standalone build tree.

## 1. The predecessor contains only original background information

For each supplied retained compact or moving frame family, the predecessor consists of:

1. Whole-fibre naturality of its actual nonlinear readout.
2. Availability, at every original parameter, of an original continuous weighted source gauge satisfying the native C0 contract.

The compact law is ClockIndependentDisplacementReadout for the original coefficient readout. It allows the bounded longitudinal clock to change while preserving transverse time, physical centre and physical displacement. The moving law is the corresponding three-equality law for the original baseReadout. Both apply to all fibre values, rather than just the derivative at zero. Naturality is outside the local-base and gauge quantifiers.

There is no physical covector, normalization, phase, phase functional, nonzero conclusion, slice, hFeatures assumption or independent frame-comparison continuity hypothesis in PaperPhasePredecessor. The native C0 input is the actual joint map continuity on an original source ball, together with original-region containment.

The low-level retainedCompactPhaseContract and retainedMovingPhaseContract functions accept already constructed references. This is a useful packaging interface, but it is not the final reduction by itself. The final paperPhaseContract explicitly constructs its references using paperPhysicalReferences on the supplied T. PaperReferences in turn obtains the signed references from the actual nonstationarity hypotheses and the signed existence theorems inside those exact supplied families.

Thus the final theorem does not obtain a phase conclusion by assuming that conclusion under a new name.

## 2. The output retains the physical objects required by the action

OriginalPhysicalPhaseSlice contains the following substantive information:

| Obligation | Literal output |
|---|---|
| A fixed original reference | An OriginalReferencePhase for the supplied tube at one raised neck, with the original full-radius chart source and actual augmented-tube graph. |
| Intrinsic smooth physical covector | ContMDiffOn of the actual cotangent-bundle section along stripMap u.map on openStrip. |
| Compact interior support | HasCompactSupport and topological support contained in openStrip for that same covector. |
| Normalization | The integral pairing of that covector with the actual longitudinal mfderiv of u is one. |
| Fixed physical phase | An open domain, continuity of the actual reference phase, membership of u, and phase value zero at u. |
| Original source functional at every later neck | A continuous linear map from that neck's original StripW1p weighted trace source to the reals. |
| Genuine hypersurface | The functional is nonzero and surjective; its kernel is closed and its quotient has real dimension one. |
| Whole original coordinate region | For every state in the original current tube.region, the shifted physical native map belongs to the fixed phase domain and its phase equals the source functional. |
| Nonvacuous original gauges | Availability of a native-C0 original gauge at every original parameter. |
| Same-gauge dual continuity | Continuity after restriction of every supplied original gauge satisfying the native C0 contract. |

The full reference radius is inherited from OriginalReferencePhase.chart_source, which is exactly openStrip times the ball of the supplied reference tube's radius. Its chart_graph is the actual augmentedTube. No extra radius is chosen by the output record.

The physical covector is not merely a smooth scalar obtained by testing one vector. The smoothness field concerns the entire intrinsic cotangent section. Normalization then applies this same section to the real longitudinal tangent vector. This distinction is essential and is preserved.

The reference, covector, domain and phase are selected before every later neck and every equation gauge. The kernel result applies to the actual late weighted source, not a surrogate model source.

The whole-region pullback is stronger than an identity only on solutions or on a newly selected small local source ball. The full nonlinear readout naturality is used by the signed consumer proofs to obtain exactly this statement.

## 3. Quantifiers preserve the original family and original gauges

The final input is a supplied RetainedPaperFrames value T. Every branch constructs output on T b. No constructor replaces T by an independently chosen convenient frame family.

For a fixed signed component, the output first raises the neck threshold. Its SameOriginalGaugePhaseContinuity property then quantifies over each later base and **every** continuous weighted source gauge G at the corresponding original base, assuming HasLocalGaugeNativeC0 for that same G.

The restricted gauge is literally:

```lean
G.pullbackParameters (neckRayInclusion start_le)
  (continuous_neckRayInclusion start_le) R₀
```

This changes the parameter domain to the later ray. The underlying real neck, original tube family, source state, source gauge and base weighted trace source are preserved. The appended continuity target is the norm topology on continuous linear maps from that fixed original base source to the reals.

The conclusion retains a positive source radius, an open induced neighborhood containing the basepoint, the original-region MapsTo clause and the original joint native-map C0 clause, alongside dual continuity. The native-gauge availability field ensures that the universal continuity statement cannot hold merely because no admissible original gauge exists.

There is a precise interface limit: these final wrappers expose existential radius/neighborhood conclusions. When a later application must retain externally named C1 witnesses, it should use the pointwise parameter-restriction and continuity lemmas on those witnesses. The wrappers do not state equality to arbitrary externally named witnesses. Their proofs retain the unpacked radius and induced neighborhood from the supplied C0 contract.

The nonnegative weight hypothesis is explicit. The output is also explicitly restricted to each originally matched u.Nonstationary. The predecessor predicates quantify over raw matched components, including stationary possibilities, but the output does not silently assert that every raw component is nonstationary.

## 4. Both signs and all nine original constructors are covered

The sign conventions agree in the compact and moving constructions:

| Breaking sign | Current endpoint | Shift in physical map and source functional |
|---|---|---|
| Negative | z minus R | plus R |
| Positive | z plus R | minus R |

The supplied strip data, full Hamiltonian chords, endpoint paths, boundary tracks, original source planes and weight remain in the types. The moving case also retains the original full ambient target and direction Bool.

Both PaperPhasePredecessor and PaperPhaseContract pattern-match all nine original PaperContinuation constructors:

| Constructor | Retained output |
|---|---|
| ordinary | Compact, both signs |
| compactPhysical | Compact, both signs |
| compactFinal | Compact, both signs |
| ordinaryToIncoming | Compact, both signs |
| incomingToOrdinary | Compact, both signs |
| selectedCompact | Compact, both signs |
| ordinaryToSelectedIncoming | Compact, both signs |
| selectedIncomingToOrdinary | Compact, both signs |
| selectedMoving | Moving, both signs |

Each output further quantifies over every stored member and every originally matched nonstationary autonomous component. The branch proofs use the references constructed for that same T b and the predecessor certificate for that same T b.

## 5. The predecessor matches the inspected original equation interface

The upstream comparison is pinned to commit `23396bf893065b17bbdf812d7d37f74a6b2259e6`. It is a source-interface comparison, not a claim that the upstream branch is compiled or merged.

At that pin, CompactReadoutNatural supplies a base readout satisfying FullFibreReadoutNatural together with the literal factorization of the coefficient readout through f.2. The existing clockIndependentDisplacementReadout_of_base theorem gives exactly the compact law required here.

The moving FullFibreReadoutNatural definition is the literal law used in the moving phase predecessor: matching transverse time, centre and frame-vector displacement gives equal physical base readouts.

The original HasLocalGaugeNativeC1 contract contains the same positive radius, neighborhood, source gauge, original-region containment and joint native-map continuity. Dropping its additional state-C1 clauses yields HasLocalGaugeNativeC0. No new gauge or source ball is mathematically needed for that projection.

The original retained continuity predicate places naturality outside the base/gauge quantifiers and retains a gauge that works for each hδ. Therefore its specialization to the fixed hδ here does not require reselecting a gauge.

The source of the separate EquationPredecessor adapter was announced during this review. That adapter has a different source pin and is not certified by this review. Its exact selected-family attachment and compiler acceptance still need their own checks.

## 6. API and acceptance limits

No definite API error was identified by reading the aggregation. Nevertheless, dependent elimination across the nine constructors, proof-irrelevant threshold witnesses, definitional source-plane equalities and conversions between the signed slice kernels and the generic record remain compiler obligations. Source reading cannot replace those checks.

The newly defined record constructors OriginalPhysicalPhaseSlice.mk, RetainedCompactPhaseContract.mk and RetainedMovingPhaseContract.mk must be included in the exhaustive public-origin audit alongside the 17 explicit declarations.

This review does not establish the paper's separate statements about differentiating translations, positivity of the translation derivative, local phase-orbit uniqueness, weighted translation kernels, Fredholm theory, regularity or nonlinear correction. Those were already distinguished in the original source-contract review.

Required remaining acceptance work is:

1. Fresh-check all exact implementation roots, including PaperPhaseContract, and the exhaustive actual-origin/public-head/recursive axiom audit.
2. Compile and independently review the exact retained-C1/naturality adapter on the same selected retained T against its immutable upstream pin.
3. Publish source-pinned build evidence and review any compiler repairs at their final integrated revision.
4. Keep the blueprint action open until those acceptance gates are met.

No manuscript edit is recommended. The output now states the intended physical phase-slice construction directly, and the remaining conditions are exposed as the original equation predecessor rather than hidden in the phase conclusion.
