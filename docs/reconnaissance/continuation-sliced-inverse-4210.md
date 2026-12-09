# Read-only reconnaissance: the original continuation sliced inverse

Date: 9 December 2026. Reviewer: session 4210, gap-review subagent.

**Status: reconnaissance only; the action is Open and is not claimed by this report.**
No Lean implementation, peer source, blueprint status, dependency, phase, frame selection, or retained datum is changed. This documentation is isolated from the finite-energy proof branch. Source inspection is pinned to [main `6bbba97e9726a202b0d3d320916f85745390ff34`](https://github.com/gexahedron/unit-vector-flows-lean/commit/6bbba97e9726a202b0d3d320916f85745390ff34); the report branch starts at newer main `0ea8642b7b2bdcd33f2ec9ebf7f48945019c7567`. The mathematical inventory below refers to the inspected pin.

## Original contract

The [unchanged milestone record](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/blueprint/milestones.json) for `continuation-maps--breaking-sliced-inverse` states:

> There are one bound M > 0 and one neck N′, common to the finite carriers of allowed breakings of all required continuation problems, such that for every allowed breaking b and every R ≥ N′ the derivative at the centre of the retained restored completed continuation equation of b at R, restricted to the one-phase slice K_R of continuation-maps--breaking-phase-slice, is an isomorphism of K_R onto the L⁴ target with inverse of norm at most M.

Its original assumptions are:

> Retain the selected problem and allowed breaking b specified in continuation-maps--breaking-preglue, the original δ, and the same preglue, frames, phase and correction family; only thresholds may increase. Use the original endpoint operator at the same δ and prove its compatibility with the spliced operator. The K-component is regular of index zero; the endpoint component is regular of index one with geometric translation kernel. mixed-regularity--hamiltonian-chart-transfer proves onto-ness only, and cylindrical-test-curves--selection-conjugacy is directional; neither supplies an unproved index or arbitrary inverse conjugacy.

The thirteen original prerequisites are:

```text
continuation-maps--breaking-phase-slice
continuation-maps--breaking-uniform-frames
continuation-maps--breaking-carrier-finite
continuation-regularity
continuation-analysis--fredholm
mixed-regularity
mixed-regularity--base-stage
strip-compactness--isolated-index-one
cylindrical-test-curves--all-strip-regularity
cylindrical-test-curves--end-data-regularity
end-blocks
mixed-regularity--hamiltonian-chart-transfer
cylindrical-test-curves--selection-conjugacy
```

At the inspected pin, phase-slice and breaking-carrier-finite are Open; the other eleven are proved. The latter Open input depends on the still-Open finite-counts action, which requires finiteness of the entire index-zero continuation fibre. A per-breaking uniform-in-neck inverse does not by itself supply the common finite-carrier bound.

## Ownership observed

The inspected [coordination record](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/blueprint/coordination.md), open issue list, and open PR list contained no explicit current claim to this sliced-inverse action. Recheck before any future claim.

Adjacent active work must be consumed on its same selected witnesses:

- [PR #134](https://github.com/gexahedron/unit-vector-flows-lean/pull/134), head `ce64be11f681e2d7f4a14d503af8c8fc723df174`: continuation equation continuity and one jointly natural, continuous retained frame family. Its current native-C1 contract also retains the actual background and offset continuity. It explicitly does not construct an inverse.
- [PR #143](https://github.com/gexahedron/unit-vector-flows-lean/pull/143), head `ddbf6036f62f3bbdb49599f3d64e884da8930487`: the fixed normalized physical covector, literal whole-region phase pullback, closed codimension-one kernel, and dual-norm continuity through the same gauges. It does not construct the quantitative translation column or spliced inverse.
- Quadradot's current `ContinuationActualIndex/` lane owns analytic moving-boundary index attachment within `cylindrical-comparison--actual-index-attachment`. Any additional native-chart/index transport should be coordinated with that owner. Its source is read-only here.
- Quadradot's disc cutoff lane is for the literal disc-face operator, not this continuation splice. Historical broad mentions of “sliced inverses/continuation” are not a fresh claim to this exact action.

## Existing proved analysis that genuinely reduces the task

| Source at the inspected pin | Exact reuse |
| --- | --- |
| [StripFixedWeightAsymptoticSplice](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Native/StripAnalysis/StripFixedWeightAsymptoticSplice.lean) | `exists_uniform_fixedWeight_nativeSplice_rightInverse` works for any finite patch index. Uniform trace-preserving patch/cut bounds, partition identity, fixed component right inverses, and vanishing actual symbol defects imply a uniformly bounded right inverse in the original `StripW1p δ ... 4`. The Neumann-series construction is already proved. |
| [StripDirectionalGauge](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Native/StripAnalysis/StripDirectionalGauge.lean) | `exists_stripDirectional_rightInverse` derives onto and a right inverse for a signed directional operator from the original growing-weight operator's surjectivity and directional Fredholmness. Dense-range intertwining is proved. It does not require making δ smaller than an inverse-norm bound. |
| [StripDirectionalRetainedIndex](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Native/StripAnalysis/StripDirectionalRetainedIndex.lean) | `directional_index_eq_growing_of_full_slope_interval` identifies the actual indices on the full retained slope interval, once directional Fredholm/right-inverse witnesses are available for every absolute slope at most δ. It is an index theorem, not an arbitrary inverse conjugacy. |
| [KernelCut](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseKernelCut.lean) | `nativeKernel_cut_injective` and `nativeKernel_finrank_le_local_sum` work for an arbitrary finite patch family. Reverse cutoff defects give an injection of the spliced kernel into the sum of the component kernels. |
| [QuantitativeSplit](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseQuantitativeSplit.lean) | `exists_quantitative_physicalKernelLift` and `exists_quantitative_rightInverse_into_physicalSlice` are already generic in the phase target. They correct an approximate physical column into an exact kernel lift, and then project a right inverse onto the phase kernel. |
| [SmoothWeightSplice](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean) | The exact gauge identity and `exists_weightedRightInverse_of_smoothWeightSpliceSymbol` return to the original completion with bound factor `exp (2*abs δ) * (1+abs δ)`, independent of R. The directional weight defect is bounded by δ/abs(s)^2. |

The full [ordinary member proof](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseMember.lean) is a useful construction template: it builds actual local models, proves two-way comparisons, constructs physical orbit columns, bounds the kernel, and obtains the literal slice inverse. Its [all-stage assembly](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseAllStages.lean) takes maxima over the original finite carrier.

The last [SlicedAlgebra](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeTrinePhysicalPhaseSliceInverseSlicedAlgebra.lean) theorem is specialized to two phases and kernel rank at most two. The one-dimensional version is a small algebraic adaptation using the already generic quantitative split; it is not the main missing mathematics. Merely writing that adaptation would not close the continuation action.

## Genuine remaining construction

Write D_R for the derivative at zero of the SAME restored section and X_R for its original weighted source. The existing [Restored theorem](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Unconditional/ContinuationBreakingFrames/Restored.lean) identifies D_R with the true spatial linearization; the additive offset has derivative zero. The geometric coefficient derivative must still retain the off-shell centre residual wherever a frame-transition formula contains it.

### A. Attach the exact two component operators

The continuation component remains at its original s-coordinate. Its model must retain the s-dependent K, original full chords and boundary tracks, original δ, and the actual regular index-zero derivative. Surjectivity plus the actual Fredholm index zero yields its inverse.

The autonomous component moves to -R for a negative breaking or +R for a positive breaking. After the established smooth-weight gauge, its natural model is the original symbol with directional slope -δ or +δ respectively. Establish Fredholmness for the full slope interval and use the exact directional-gauge/index results above to retain its actual one-dimensional translation kernel.

The [NativeRegularAt definition](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean) retains a specific native chart and represented state, not surjectivity in every independently selected chart. Either use that exact derivative as the component model or prove the required completed frame/trace comparison. Onto transfer alone does not establish a kernel/index identity.

Likewise, [indexZeroContinuation](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeContinuationCountColumns.lean) accepts an arbitrary index function. Its equality-to-zero subtype alone does not establish that the actual retained analytic derivative has index zero. The allowed-breaking carrier must connect its index witness to that identical operator. This is a carrier/interface obligation, not evidence that the paper's mathematics is false.

For cylindrical endpoints, [DirectionalPhysicalExterior](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Pairwise/NativeCylindricalIndexTwoBoundaryDirectionalPhysicalExterior.lean) already provides a physical-section directional Fredholm/right-inverse theorem, but its actual frames, signed end-model hypotheses and retained δ still have to be attached to these same endpoints. Do not select a new smaller cap or use a different end datum.

### B. Prove the actual uniform two-way splice estimates

Construct bounded cut and patch maps preserving the true source trace planes, with exact partition of unity and bounds independent of R. Prove BOTH:

- forward operator defects tend to zero in operator norm, providing the actual uniformly bounded right inverse;
- reverse operator defects tend to zero, excluding additional kernel directions.

At coefficient level these are the two inequalities comparing the actual gauged symbol composed with a patch's first jet to the patch composed with the translated model symbol, and the analogous cut-map inequality in the opposite direction.

The existing [compact splice geometry](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Unconditional/ContinuationBreakingFrames/BreakingSplice.lean) and [moving splice geometry](https://github.com/gexahedron/unit-vector-flows-lean/blob/6bbba97e9726a202b0d3d320916f85745390ff34/JainFirst/Unconditional/ContinuationBreakingFrames/MovingSplice.lean) provide certified component transports, exact exterior map/frame identities, and uniform derivative bounds. They do not yet provide this continuation-specific two-way completed operator comparison.

A plausible construction uses two overlapping component patches: the unshifted K model and the signed autonomous model. The transition is near -R/2 or +R/2 inside the exact autonomous collar. Component end-jet decay controls the geometric/coefficient error there, while long cutoffs give derivative errors tending to zero. A third invertible chord model is also possible, but the original weight crossing at s=0 remains in the K component; the ordinary three-piece model cannot simply be copied unchanged.

The actual estimates must include full time-dependent matched chords, fixed or moving boundary planes, the physical planar gauge in the moving constructor, and the residual-dependent term of the off-shell linearization. Uniform boundedness alone is insufficient; the relevant defects must tend to zero.

### C. Quantitative transversality for the SAME one phase

Let λ_R be the functional supplied by the physical-phase lane. Build a column U_R from the actual geometric translation field of the fixed autonomous component, transported and cut into X_R. Obtain uniform bounds after the natural exponential normalization:

- Λ_R = exp(δR) λ_R has uniformly bounded norm;
- U_R has uniformly bounded norm;
- D_R U_R tends to zero;
- Λ_R U_R tends to the identity on the scalar phase target.

Multiplication of λ_R by a nonzero scalar preserves its exact kernel, so this normalization does not change the supplied slice.

The reverse-cut estimate and component kernel dimensions give dimension at most one for ker D_R. The corrected physical column gives the complementary nonzero direction. Apply the generic quantitative split to construct a right inverse whose range is exactly ker λ_R, and prove injectivity there. No spliced onto, inverse, kernel-dimension, phase-response or centre-energy conclusion may be introduced as an unexplained final premise.

### D. Assemble only after the actual estimates

Package both breaking signs and all nine original paper constructors on the same jointly retained family. Then take maxima over the original finite allowed carriers. Do not create another frame selector or infer equality between independent choices. No redundant family wrappers are provided in this report.

## Assessment

This is a realistic substantial next analytic lane because the fixed-weight parametrix, reverse-kernel bound, directional index transport and quantitative slice algebra already exist. Its meaningful deliverable would be the actual continuation two-way operator comparison and component attachment, followed by the normalized physical column.

It is not a short wrapper task, and a closed all-carrier uniform theorem is not presently unconditional: the original phase and finite-carrier inputs remain Open. A genuinely proved per-breaking estimate can be assembled conditionally on those exact original inputs; it must not be advertised as constructing them.

No manuscript mismatch requiring an edit was established by this reconnaissance. The main hazards are incorrect completion/index transport, discarding the off-shell residual term, replacing the supplied phase/frame family, and confusing a generic parametrix implication with the missing geometric estimates.
