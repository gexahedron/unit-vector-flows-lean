# Next paper-facing local-S frontier

Assessment date: 6 December 2026. Read-only reviewer: `trine_class_design`.

**Snapshot:** main `4fa157b62440a581d2c77c75c2e8950adda25fb9` of `gexahedron/unit-vector-flows-lean`. The complete inspected `blueprint/coordination.md` has SHA-256 `35ec16336a1ef7957c1a8ec70157e5cdc33273b66553dff6f405dc5a34a97db4`. Statements, assumptions and dependency lists were read from both `blueprint/milestones.json` and `blueprint/atomic/catalogue.json` at this commit.

This is planning evidence. No action was claimed, proof edited, test run or status promoted. Ownership must be checked again against the latest coordination before a future claim. Our pending compact-escape and continuity applications are not treated here as accepted compiler evidence.

## First priority: neck-length injectivity

**Exact action:** `gluing-uniqueness--trine-injectivity` — Open at the snapshot.

For every member of the same complete finite carrier, the action requires a later neck threshold such that equality of the original native translation classes of the same coherent family's recoveries at two necks implies equality of those necks. Retain the original datum, positive weight and rate, original cap proof, packets, offsets, component representatives, source identifications and nonstationarity threshold.

The coherent producer already supplies corrections in the two-phase slice. In `JainFirst/Unconditional/TrineCoherentCorrections/Interfaces.lean`, `TrineCoherentCorrectionFamily.inverse_range` identifies the inverse range with `twoPhaseSlice`, and `correction_range` puts the chosen correction there. Its `unique_in_range` compares zeros only for the **same branch, same neck, same original offset section and same inverse range**, inside its fixed small ball. It does not compare different necks, arbitrary translated representatives, or arbitrary nearby native strips. The existing source equivalences alone do not provide such a comparison.

The missing geometric construction is a translation-covariant pair of physical phase-zero positions, with control ensuring that any quotient identification uses the correct two component windows. Their difference must yield a translation-invariant neck readout calibrated on the same C, for example

\[
\nu([g_{b,\ell}])=\tfrac12\bigl(\operatorname{pos}_v(g_{b,\ell})-\operatorname{pos}_u(g_{b,\ell})\bigr)=\ell,
\]

with signs fixed by the repository's original shift convention. The exact calibration is part of the proof obligation. Small correction size and convergence alone do not establish it.

Available physical phase APIs are in `JainFirst/Pairwise/NativeTrinePhysicalPhaseSlices.lean`, namespace `JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices`: `OriginalComponentPhase.physical_translation_one`, `.phase_at_original_zero`, `.nativePhase_continuous`, and `TrinePhysicalTwoPhaseSlices.pullback_left` / `.pullback_right`. These connect the original physical phases to the original source functionals. `exists_trinePhysicalTwoPhaseSlices_on_original_family` retains those phases on the original family. The graph's phase-slice input is proved. The separately owned coherent recovery, nonstationarity and physical-jet actions supply the other required geometric inputs; this proposed lane must consume their results without taking over their construction.

**Paper correspondence:** `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, lines 2814–2845 in the pinned snapshot, constructs the compactly supported physical phase, normalizes its translation derivative, obtains a unique small shift to the slice, and excludes other shifts using freeness and full-square closeness. This supports the route, but does not itself supply the two-component neck calibration. No paper error was established by this assessment.

## Second priority: local fullness in the original quotient

**Exact action:** `gluing-uniqueness--trine-local-fullness` — Open at the snapshot.

For each neck strictly beyond the injectivity threshold, the image of every containing open neck interval must contain a neighbourhood of the same glued class in the original native quotient. The endpoint of the ray is excluded by the contract.

Once the preceding injectivity action and the same-C continuity application are available, restrict their actual curve to a one-dimensional native quotient chart. Continuity and injectivity in that real chart yield local openness by the real interval argument (equivalently, one-dimensional invariance of domain). This is a bounded topological consumer, but the chart must be a chart of the actual same-C recovered strip.

The existing APIs are `TrineSpatialGluingNativeQuotientData.exists_curveData` and `TrineSpatialGluingNativeCurveData.coordinate`, `.point_mem_coordinate_source`, `.coordinate_point` and `.coordinate_symm_zero`, in `JainFirst/Pairwise/TrineSpatialGluingNativeCurve.lean`. The coordinate is an `OpenPartialHomeomorph` from the original `StripModuli` to the real line. The native quotient coverage action `varying-vertex-data--native-quotient-coverage` is proved at the snapshot.

The still-Open input `local-index-gluing--trine-coherent-recovered-index-two` must attach that one-dimensional geometry to the same C. The earlier theorem `exists_trineHeight_family_uniform_gluingNativeCurve`, in `JainFirst/Pairwise/TrineHeightGluingNativeCurve.lean`, is a useful exact template: it retains the original before-datum cap and proof `δ < κ`, actual all-strip regularity, chain index additivity, and the same strip's class identity. An older family's recovery or chart cannot simply be inherited. Work on this consumer must leave the index, class and weight construction lanes with their owners.

## Downstream scope: broken-strip collars

**Exact action:** `collar-coverage--broken-collar` — Open at the snapshot, with 24 direct inputs.

For local S, the same continuous injective neck curve with local fullness can give a homeomorphism of an open neck ray onto its open quotient image; reparametrization by `exp(-ell)` then gives the punctured interval parameter. This is useful supporting work after the two actions above.

The whole action also quantifies over every required ordinary stage. Local-S C cannot close that broader statement. Sequence coverage, equivalence with `FullConverges`, Sobolev realization and overlap coherence remain separate obligations on the same maps. Their stronger acceptance interface is `NativeEndGluingAcceptance` in `JainFirst/NativeInterface/V2/Gluing.lean` (definition beginning at line 36). Thus the first two local-S actions are the better immediate assignments.

## Ownership evidence and boundary

Neither exact local-S injectivity nor local-fullness ID occurs anywhere in the pinned coordination file, including its older rows. The active `c583` application lane explicitly excludes injectivity, fullness and collars. Our two lanes also exclude them. The coherent producer claim is released and claims none of its application actions; the physical sliced inverse, ordinary inverse, class/weight/index/energy, continuation and end-block scopes remain separate. The sole occurrence of `collar-coverage--broken-collar` is in an earlier design note describing an unclaimed consumer, not a reservation.

This establishes only that no conflicting reservation was found in the complete inspected snapshot. It cannot certify the absence of a later claim or an unrecorded parallel conversation. Recheck and publish a narrow claim before implementation.
