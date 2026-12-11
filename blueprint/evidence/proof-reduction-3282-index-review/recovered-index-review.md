# Recovered continuation index: bounded independent review

## Decision

**Do not retire `continuation-maps--breaking-recovered-index-one` at this checkpoint.** The accepted analytic argument already proves index one for the original corrected completed equation and its literal recentered fixed-datum coefficient realization. The remaining attachment to the original retained Hilbert-family continuation chart has not become an application of an accepted comparison theorem. Removing the action would hide that attachment rather than decrease the work still to be formalized.

Review base: `c76a49c3a37f54b3885fff6e4949ef29e232662a`. This is a read-only mathematical feasibility review; no active action, source, manuscript, witness or ownership was changed. The full original action and hashes of the inspected sources are saved beside this review.

## Exact original target

For the same selected coherent correction family, original weight, preglues, frames, phase slices, inverses and corrected zeros, one common later neck must give Fredholm index one for `RetainedNativeChart.stateLinearization` at each literal native recovery. The contract explicitly includes all three steps: codimension-one slice to full index, perturbation to the corrected zero, and index-preserving attachment to the original retained native continuation chart. Surjectivity transfer alone does not discharge the third step.

The review preserves [owner #149](https://github.com/gexahedron/unit-vector-flows-lean/issues/149), session `9cb29c9dd83d`. Its [merged proof checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/issues/149#issuecomment-7555939687) is PR #150, merge `2b505144d4817282163a132cef8e1723310afbec`. The comment explicitly records the fixed-datum result and the remaining retained-atlas attachment. Issue #167 explicitly excludes ownership of recovered breaking index one; its separate actual cylindrical relative-index work does not close this action.

## What is already supplied

`ContinuationBreakingIndex/OriginalInverse.lean` exposes both fixed-recovery and whole-family consumers. They use the literal supplied full-source right inverse, its exact range equal to the original phase kernel, and its original norm bound. The slice inverse is the codomain restriction of that same map. No inverse or bound is chosen again.

The accepted derivative estimate and correction decay give the smallness condition after increasing the neck. `exists_actual_native_index_neck_of_original_rightInverse` supplies one later neck for each supplied family; taking the maximum over the already finite carriers is not a new analytic obligation. Its conclusion is a `RecenteredFixedCoefficients` object whose tube at zero equals the literal recovered map, with Fredholm state linearization of index one.

`RecenteredFixedCoefficients.stateLinearization_eq_original_derivative` identifies that coefficient linearization with the derivative of the original restored equation at the same correction. Thus the analytic persistence is already real progress, rather than a theorem assuming corrected-point Fredholmness or its target index. It was credited by the owner's accepted checkpoint and is not new progress attributable to this review.

## Comparison routes checked

| Candidate donor | What it supplies | Remaining mismatch with the original target |
| --- | --- | --- |
| `NativeOrdinaryCoherentIndexApplication.exists_coherentFullDerivativeIndexTwoNeck` | Index two on the same supplied ordinary coherent family and original retained operators | Its packet/class argument is for ordinary fixed branes. It is not a generic analytic theorem for a moving continuation chart. The rejected coefficient-class shortcut from evidence920f is still rejected. |
| `Analysis/LocalSectionIndexTransfer.index_eq_of_local_section_morphism` | Index invariance under a specified differentiable local section morphism and bounded linear source/target equivalences | It assumes the actual local section relation and equivalences. It does not construct them from equality of physical centre maps. |
| `ContinuationIdentityFace/FrameGauge.fredholm_index_of_exact_fibreGauge` and `fredholm_index_stripJetOperator_of_exact_fibreGauge` | Exact index invariance on the unchanged completed weighted spaces | They require the actual bounded inverse `StripFibreMap`s, trace transport and completed intertwining identity. Those are exactly the missing attachment data. |
| `ContinuationIdentityFace/ExactConjugacy.linearizations_fredholm_index_eq_of_same_normalization` | Derives the needed first-jet comparison for two fixed-boundary spatial sections | Its native strip comparison explicitly assumes a zero Hamiltonian and ordinary fixed-boundary tubes. Applying it to the full selected nonautonomous continuation problem would require a new adapter, not merely an instance substitution. |
| `StageGluing/BaseCorrection/Onto/Residual.tubeResidualH_derivative_conjugate` and `.../Bridge.spatialChartIndependenceH` | Physical residual conjugacy with a Hamiltonian term, and transfer of surjectivity for realized ordinary strip charts | The bridge's output is onto, not equality of Fredholm indices. Its datum is an ordinary strip datum, with time/target-dependent ambient fields, rather than the original full continuation-family chart. |
| `ContinuationActualIndex.retainedMovingK_stateIndex_of_originalPacketWeight` | Index comparison for a supplied original selected moving K operator with its exact physical tube, compact frame, trace and Lagrangian readouts | The required physical realization identities are still inputs. The recentered gluing tube is not identified with this selected physical tube merely because they have the same centre. This is not a replacement for the missing comparison. |

## Newer draft comparison is relevant but does not close the gap

The checkout contains a more directly relevant candidate than the ordinary zero-Hamiltonian comparison:

`NativeSelectedContinuationReadoutDerivativeConjugacy.continuationReadout_originalDerivative_intertwines`.

It addresses two original continuation sections at the same actual family parameter and native solution. It constructs bounded source and target readout equivalences, uses the full first-jet product rule, and states an exact derivative intertwining identity. If its hypotheses and proof are accepted, the existing exact Fredholm-index transfer theorem is an appropriate final consumer; an additional onto-only argument would be unnecessary.

There are two decisive limits at this checkpoint.

1. The derivative-conjugacy file and its geometry, completed-equivalence, frame-change and geometric-jet dependencies are expressly marked **uncompiled source candidates, outside production/contribution acceptance**. Their presence on main is not a compiled or accepted donor theorem. This review did not run or claim a compiler acceptance of that package.
2. The theorem takes **two already realized `RetainedNativeChart` objects**, each with `ChartReadoutGeometry` indexed by that literal chart and its own coefficient background. The accepted breaking-index result produces `RecenteredFixedCoefficients`, not such a Hilbert-family chart. `ChartReadoutGeometry` additionally requires the exact feature/background-jet identity and readout identity on the original radius. Neither that retained chart nor those identities may be inferred from equality of the centre maps.

One could attempt to generalize the draft's geometric calculus to the fixed-datum recentered object, or extend that object to an actual retained parameter-family chart. Either route still needs a proof of the actual weighted frame maps, full moving trace transport and first-jet intertwining on the supplied objects. The second route must also supply the original parameter-family section and native-zero neighbourhood rather than silently replacing them by a new independent chart. `NativeSelectedContinuationZeroChartsSelectedHomeomorph.exists_continuation_nativeZero_homeomorph_of_sameChart` exposes these recovery/native/readout premises rather than deriving them from a centre-map equality.

The newer draft therefore gives a concrete implementation direction for the current owner. It does not yet turn the remaining action into a proved generic application, and counting it as a new simplification would leave the same substantive adapter uncharged.

## Preservation and stopping point

The result is a **negative retirement decision**, not a claim that the mathematical index statement is false or that no useful reuse is available. The retained target is still feasible by exact coordinate invariance; the analysis identifies which concrete comparison must be accepted. No coefficient-label enlargement, collared-class identification, new selected weight, substitute correction family, or fresh independent native chart is used. No new active obligation is introduced. The existing recovered-index action remains the honest place for the remaining work.

Only this review directory was written. No active source or blueprint mutation and no duplicate owner implementation was attempted.
