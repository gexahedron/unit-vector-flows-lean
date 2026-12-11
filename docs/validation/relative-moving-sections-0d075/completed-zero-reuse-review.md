# Completed-zero and native-chart reuse review

Action: `continuation-analysis--parameter-sections`; claim #170. Independent source analysis by `claims_scout`. This is a roadmap of existing proved interfaces, not an assertion that the missing adapters have been implemented or compiled.

## Exact remaining contract

The parameter-sections action retains local native zero correspondence including relative boundary charts. Its original prerequisite `continuation-analysis--native-local-zeros` additionally requires native-to-weighted coverage and smooth finite-energy recovery jointly with the allowed parameters in the compactness topology, and explicitly says to restrict those same family-preserving charts to the relative H when parameter-sections is constructed. Merely proving a core-zero equivalence, or only regional weak recovery, does not discharge this inherited obligation.

The new constructed section treats the manuscript family `translatedData Kplus.family Kminus.family bplus bminus T (cplus,cminus)` and the corresponding relativeMovingTube. The existing selected-family wrappers use a fixed physical tube with `AdmissibleContinuationFamily.data : HilbertParameters -> ContinuationData`. A single central perturbation family is not interchangeable with the manuscript's neck and two Hilbert directions.

## Reusable regularity theorems

| Required step | Existing exact theorem | Necessary adaptation |
| --- | --- | --- |
| Regional zero to closed-strip weak CR predicate | `SpatialStripTube.nativeContinuation_zero_isWeakCauchyRiemannOn`, `NativeSelectedContinuationZeroChartsInterior.lean` | Its proof is reusable with the new `nativeRelativeContinuation_gauge_completed_zero_weakEquation`, fixing the parameter and using the postcomposed physical tube. The existing wrapper is selected-family specific. |
| Principal complex structure squares to minus identity | `SpatialStripTube.continuationPrincipalInFrame_mul_self`, same file | Already arbitrary `D : ContinuationData form` and arbitrary actual tube; instantiate directly. |
| Smooth interior | `TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`; application in `SpatialStripTube.nativeContinuation_zero_smooth_interior`, same file | Freeze the actual parameter in the already constructed smooth G/F; retain the original coordinate value and weak derivative. Use actual gauged coefficients for J squared equals minus identity and compose with the gauged tube for physical smoothness. |
| Smooth moving lower boundary | `NativeSelectedContinuationZeroCharts.continuation_completed_physicallySmooth_at_track_edge`, `NativeSelectedContinuationZeroChartsFixedBoundary.lean` | Already accepts any exact datum/tube, actual coefficient equalities, weak CR predicate, smooth embedded Lagrangian track graph and literal boundary trace. Does not require the state to be in the smooth core. |
| Smooth fixed upper boundary | `NativeSelectedContinuationZeroCharts.continuation_completed_physicallySmooth_at_fixed_edge`, same file | Already accepts any datum/tube, original upper smooth Lagrangian embedding and literal trace. |
| Moving track graph embedding | `NativeCylindricalSelectedComparison.movingTrackGraph_isSmoothEmbedding`, `NativeSelectedContinuationZeroChartsMovingTrack.lean` | Use the actual finite-neck clock, which is smooth by `NativeRelativeContinuationMoving.contDiff_compactClock_stripParameter`; retain the identity-neck original embedding and the appropriate clock difference. |
| Actual lower slices are Lagrangian | `NativeRelativeContinuationMoving.lowerSlice_isLagrangian`, `NativeRelativeContinuationMovingTracks.lean` | Combine with exact `retainedReferenceLowerGauge_eq_actualLower`; no central splitting of J is required. |
| Physical smoothness to original coordinate smoothness | `SpatialStripTube.continuation_value_smooth_of_physicalSmooth`, `NativeSelectedContinuationZeroChartsReconstruction.lean` | Generic arbitrary tube and true readout. At each parameter the source coordinate, core, region and radius of the postcomposed tube are unchanged. Existing interface takes a compactified feature; preserve it or adapt the proof using the bounded feature closure. |
| Coordinate smoothness to original core | `SpatialStripTube.mem_core_of_fullBoundedValue_contDiffOn` | Use the unchanged retained nonnegative weight and region. |

`Unconditional.ContinuationBreakingFrames.FramedSectionAt.zero_smooth_closedStrip_moving` is a useful already-composed proof template in `Unconditional/ContinuationSmoothRecovery/Boundary.lean`. It cannot directly consume this new section, because its input is a restored breaking-frame record, not our parameterized relative section. Its underlying interior and boundary theorems are reusable as listed above.

No new elliptic regularity theorem is required for completed-zero smoothness. The remaining work is faithful adapter construction and actual finite-neck boundary geometry.

## Finite energy and exact native recovery

`SpatialStripTube.continuation_native_of_completed_zero` in `NativeSelectedContinuationZeroChartsReconstruction.lean` proves the desired endpoint form of recovery for a selected fixed-tube family. It assumes closed-strip physical smoothness, positive delta, bounded feature first jet, exact core-zero equivalence, full ends and sides, original center full end jets, and exact endpoint data. It therefore is not directly applicable to a varying relative gauge.

Its lower-level inputs provide the following reuse points; the energy step still needs an adapter for the actual translated datum:

- `SpatialStripTube.continuation_memLp_physicalLongitudinal_anchored_two` in `NativeSelectedContinuationZeroChartsAnchoredLongitudinal.lean` transfers L2 longitudinal velocity from a known center to the actual regional state using the same readout/radius and original positive weight.
- `SpatialStripTube.continuation_centre_memLp_longitudinal_two` in the same file derives the original solution's L2 velocity from its full chord jets.
- `Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp` in `NativeSelectedContinuationZeroChartsEnergy.lean` requires the specific hypotheses `A.ExactOnStripData Pminus (Iic 0)` and `A.ExactOnStripData Pplus (Ici 1)`, in addition to physical closed-strip smoothness, the literal equation and ambient L2 longitudinal velocity. The translated-data tails at neck-dependent cutoffs do not directly supply those fixed-tail hypotheses. In the proof of its density-bound supplier, the two exact-tail assumptions are used only through their `complexStructure` fields, to identify J before and after the bounded longitudinal coefficient clock. `translatedData_sameComplexStructure`, together with `data_structure`, already identifies the actual translated datum's J with the original autonomous J at every longitudinal coordinate. A weaker density-bound/energy adapter using this global J identity should therefore reuse that proof without changing the map, equation, weight or derivative. That adapter has not been constructed or compiled; the present theorem is not a direct application to `translatedData`.

At a new parameter, the gauged center generally is not a solution of that parameter's equation. One must not manufacture a ContinuationStrip for that center to call the selected wrapper. The correct argument is that the original center already has L2 velocity, the relative gauge is identically the identity outside a bounded longitudinal window, and the smooth difference has compact support. This gives L2 velocity for the gauged center without asserting a false PDE. `relativeContinuationTubeGauge_eventually_identity` in `NativeRelativeContinuationSectionMovingFreeze.lean` supplies the exact local tail identity.

The positive-weight hypothesis is essential to the existing L4-to-L2 transfer. The constructed section presently allows nonnegative delta; a native-recovery consumer can use the retained admissible positive weight, without shrinking or selecting another delta.

## Native-to-weighted coverage and topology

The strongest existing direct raw inverse supplier is `CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_variableRate` in `NativeSelectedContinuationZeroChartsNativeRecovery.lean`. For one retained raw compact tube, frame, trace planes and original weight it recovers a genuine regional state from every sufficiently close smooth map satisfying the same boundary supports and first-jet decay with some rate strictly larger than the original weight. The neighborhood is chosen before the perturbed map. `exists_sameChordContinuation_ambient_firstJetDecay` in the same file already accepts different continuation data and different boundary tracks as long as both full endpoint paths are identical; its rate is chosen from the supplied original end-jet witnesses and remains above the original delta.

For the varying-neck application, pull each actual nearby map by its own inverse relative gauge into the same retained identity-neck raw tube. Joint continuity in the neck and physical map must supply one open neighborhood in the product topology. Common exact gauge tails allow transfer of the full same-chord first-jet decay. The original boundary embeddings must be retained throughout; the new exact gauge/brane equalities supply their identity. A direct selected-family call at a fixed neck would not establish this joint coverage.

`SpatialStripTube.exists_relativeSection_value_factorization` in `NativeSelectedContinuationZeroChartsRelativeFactor.lean` is already generic in the normed parameter type, so it can consume the complete neck-and-two-Hilbert parameter and the exact new G/F. `exists_isEmbedding_value_parameter_on_relative_zeros` supplies the inverse-topology step once the exact original fixed-state derivative has closed range and finite kernel.

`SpatialStripTube.exists_continuation_nativeZero_homeomorph_of_closedRange_finiteKer` in `NativeSelectedContinuationZeroChartsHomeomorph.lean` combines coverage, native recovery, and a continuous physical-to-value readout with that factorization. It is currently specialized to one fixed physical S and HilbertParameters. Generalize the proof to the physical map `(p, b) -> (p, S_p.map b)` and the joint gauge-dependent inverse readout, preserving the actual section and exact derivative. Its closed-range/finite-kernel input must refer to the same constructed state derivative. It must not be discharged by the derivative of an independently constructed chart.

## Retained-geometry interface: implemented after this review

The first reviewed `MovingReferenceReadout` recorded the forward finite readout, source background, exact physical tube, boundary and tangent identities, while its internal ambient frame Fr, compact tube T, raw weighted tube Raw, compactified feature and exact gauge equality were hidden. The inverse supplier needs those same witnesses and cannot recover them from a finite forward readout alone.

The independently reviewed revision now exposes those existing local witnesses directly: compactFeature/feature equality, actual referenceFrame and referenceCompactTube, original boundary membership, literal trace-plane equality, exact raw compact tube, radius and center/frame identities, and tube_eq_relative_raw. It also retains the already proved raw feature first-jet bound for that same Fr. All fields are assigned existing constructor witnesses, with no new selection or assumption. This interface obstruction is therefore resolved in the source contribution. Its consumers for native coverage, energy and inverse topology still need construction and verification.

## Review conclusion

The current contribution removes the actual moving readout, coefficient smoothness/native matching, original full-end-jet attachment and full parameter-tangent gaps. The remaining smoothness bootstrap is a direct reuse of established general interior/edge PDE theorems. The retained raw-geometry interface is now exposed. Full action closure still requires completed finite-energy recovery, joint native coverage, continuous inverse readout and same-state derivative topology argument for the relative family. The original catalogue action should remain Open until those conclusions and fresh executable evidence are supplied.

## Roadmap correction after the frozen diagnostic checkpoint

The diagnostic archive collected at source commit `7111b973ca114feec5f479d374e32fcfe90ae160` preserves an earlier version of this review that incorrectly claimed the translated-data tail theorems directly discharge the energy theorem's data hypothesis. They do not: the existing theorem requires the fixed collars `Iic 0` and `Ici 1`. The corrected adapter requirement is stated above. This correction changes the roadmap only; no mathematical source or original diagnostic archive was modified, and no energy adapter or completed native atlas is claimed proved.
