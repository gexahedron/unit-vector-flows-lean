# Current-paper contract review: relative homotopy regularity

Reviewer: /root/paper_audit. Read-only mathematical/source-contract review, 10 December 2026.

Pinned current main: bb6957099011e07b7776e223e38c2c3403485c2c.
Reviewed implementation snapshot: d8941f8f66017af24b1d49c2d91ebff87106a8a6, including Original blob e43e7404b5bb14ca27c6749725f5f528b1f5b6d2 and Aggregate blob 3c7778cd962ad821998212c954a8129ddbaa5612.
No Lean source, manuscript, blueprint record or status is changed by this review.

## Findings

The frozen implementation is a faithful conditional reduction for the retained moving-comparison branch. Compact fixed-boundary relative homotopies remain in the chosen paper and in the accepted reconstruction. The reconstruction removed an additional finite comparison-map face; it did not remove the compact branch. The exact global-in-c analytic hypotheses in Original agree with the current upstream contracts. The final choice inside a preassigned ball is an additional conclusion of that global genericity argument, not an assumption that all analytic statements are restricted to the ball.

This review grants no compilation or blueprint-action acceptance. The actual all-native Fredholm/onto/cover/identity attachments remain supplied inputs, and the compact original-family consumer is absent.

## 1. Compact comparisons are still required

The current TeX blob is 4abf5fbc99229a6d8eac2d6201aad6423053d418, identical to the paper in the frozen implementation checkout.

- [Section 3, lines 759–801](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L759-L801) retains fixed boundary structures and ordinary continuation chain homotopy equivalences between regular data. Negative expected dimension excludes bubbles in the inverse homotopy.
- [Lines 803–811](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L803-L811) use that fixed-pair continuation argument after Hamiltonian transport.
- [Section 3.1, lines 1360–1406](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1360-L1406) define the moving two-component relative perturbation, fixing both selected comparison members and prescribing the identity and broken ends.
- [Lines 1408–1420](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1408-L1420) explicitly retain compact fixed-boundary round trips and their additional relative Hamiltonian.

The accepted [reconstruction, lines 5–19](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/evidence/open-obligation-reduction-20261210/mathematical-reconstruction.md#L5-L19) names both literal families: the moving translatedData and compact selectedCompactRelativeData. Its correction is identity at zero neck and the same two comparisons at infinity, with no extra finite comparison face.

The current continuation-data contract still includes compact fixed-boundary pairs, ordinary-stage pairs, ordinary-to-cylindrical compact physical/final pairs, and moving comparisons. Current continuation-regularity likewise retains its compact cases. These are not obsolete solely because the homotopy child contracts emphasize the remaining moving case.

Therefore the concrete Original/Aggregate statements should be described as retained moving-family regularity. The generic selection/index modules can support a compact specialization, but they are not themselves an exported exact compact-family adapter. Removing compact comparisons from the claimed full action would require an explicit mathematical contract change, which this review neither proposes nor makes.

## 2. Mapping the frozen inputs to the current seven predecessors

The current node records are in [milestones.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json).

| Current predecessor | Current status | Exact role in Original/Aggregate | Remaining attachment |
| --- | --- | --- | --- |
| [parameter-data](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18035) | Formalized | The retainedData hQ W p s b, opposite Kfirst/Ksecond families, selected bfirst/bsecond, full chords, translatedData and lowerTrack are literal in all native strip types. Aggregate records these choices before c is selected. | No additional finite face is assumed. Family identity/broken-limit facts remain those of the existing producer. The concrete adapter handles the moving family only. |
| [parameter-sections](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18067) | Open | OriginalMovingChart retains the original tube, full ends/sides, both tangent-plane equivalences, coefficient realization, background, radius and original weight. sectionMap is the literal spatialRelativeSection and physicalMap the literal relativeMovingTube. Smoothness, physical residual and the native-to-zero implication are derived. | Construct discharges this chart geometry/coefficient packet pointwise from the actual retained reference readout/rates. The full relative native zero-chart correspondence and countable supplied atlas are still not constructed by the frozen module. |
| [parameter-fredholm](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18096) | Open | hFredholm / OriginalMovingSelectionInputs.fredholm is Fredholmness of the literal fixed-c derivative in state and neck, at every represented positive-neck native solution in the selected charts. | Exact same-section attachment at every represented state is required. A centre-only reference theorem does not by itself fill this field. No separate numerical index relation is assumed. |
| [universal-onto](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L17913) | Formalized | This is a source of the actual weighted Hamiltonian-direction argument used by the following predecessor, not an extra duplicate hypothesis of Original. | Fixed-comparison universal onto-ness cannot simply be substituted for the relative round-trip operator. Its permitted directions and actual parameter derivative must be attached to the same relative section. |
| [parameter-universal-onto](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18153) | Open | hTotalOnto / totalOnto is onto-ness of fderiv of the original joint section in state, neck and both relative parameters, for every represented native solution at positive neck. | The literal c-derivative identification and cokernel-annihilation argument remain required. No selected-fibre regularity is assumed. |
| [parameter-chart-cover](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18176) | Open | A countable selectedChart index and hCover / cover represent every positive-neck native solution by the same physical map, exact neck and c, inside the original finite-neck neighborhood and smooth core. Aggregate intersects residual conditions over a countable supplied problem family before choosing c. | Actual cover assembly and its complete stage/direction/full-chord-pair indexing remain to be plugged in. The current upstream open-chart/homeomorphism contract is stronger than the observations consumed here. Original no longer assumes second countability: existing native-jet and Hilbert theorems supply it. |
| [identity-face-regularity](https://github.com/gexahedron/unit-vector-flows-lean/blob/bb6957099011e07b7776e223e38c2c3403485c2c/blueprint/milestones.json#L18130) | Open | hIdentity / identity requires the literal identity state derivative to be onto at the retained weight. Original proves state-plus-neck onto by inserting zero neck velocity. Identity charts can lie outside the positive-neck countable subfamily. | Transfer from the cylindrical strip chart to the relative continuation chart at the same weight remains required. No c-direction is used at the face where those directions vanish. |

The positive-neck cover must retain the smooth-core and physical readbacks of the original charts. A bare topological zero correspondence does not automatically provide those observations. The established RetainedNativeChart convention includes core_of_native, and the relative section/native-chart predecessors are the appropriate place to supply the corresponding facts. Our result does not require an additional arbitrary derivative-conjugacy equation.

## 3. Whole-parameter-space versus prescribed-ball quantifiers

There is no current global-c mismatch for the moving branch.

- parameter-universal-onto explicitly says every relative c, every positive neck and every complete chord pair.
- parameter-chart-cover covers the positive-neck zeros of the same two-sided parameter family, without restricting c to a ball.
- parameter-sections asserts joint smoothness of H at its original state and parameter arguments.
- parameter-data retains all candidate relative parameters; the final regularity action performs the one choice.
- identity-face-regularity uses H_{0,c} = ofStripData A, with the same state operator and weight, not a nonzero relative perturbation at zero neck.

Only the uniform curvature allowance is restricted to a ball chosen beforehand. Neither Original nor Aggregate assumes a uniform energy/curvature estimate for unbounded c. Their final open-ball theorem may be specialized to centre zero and the prescribed radius. The chosen c lies in the corresponding closed ball as well; each Hilbert component is bounded by the product norm. Thus the same radius supplies the existing analytic allowance.

If future upstream analytic statements were deliberately restricted to an admitted open parameter set V, a faithful localization would restrict nativeDomain by c in V, require Fredholm/onto/cover/identity only there, and select inside a nonempty open subset of V. That weakening is not required by the currently published contracts, so no localization edit is proposed.

## 4. Exact remaining scope and genuinely additional assumptions

The frozen theorem does not add positive-neck regularity as a premise, a chosen-good-parameter premise, a residual-set premise, an energy cutoff, a fixed-index restriction, a different weight, or an identification of finite continuation data with an algebraic composition.

The pointwise constructor uses nonnegative delta and the original outgoing/incoming spectral-rate certificates. These are existing retained-weight/end inputs; the paper's positive retained weight supplies nonnegativity. The finite-dimensional feature space and canonical state/parameter second countability are known constructions, not new analytic obligations.

Two application boundaries must remain explicit:

1. Aggregate proves the conclusion for the supplied countable problem enumeration. It fixes the graph, edge, hQ, W, p and delta, while problems vary over stages, directions, selected members/families and full ordered chord pairs. It does not prove within its current statement that a particular enumeration exhausts every paper problem. Finiteness of stages/directions and the proved full chord carriers make this standard enumeration dischargeable under the existing chart-cover attachment; it is not a new analytic gap. Likewise, any desired simultaneous outer aggregation over different edges or packets still has to be instantiated explicitly.
2. There is no concrete compact fixed-boundary relative-family consumer in the frozen seven-module package. Compact cases remain required by the full paper and reconstruction.

The exact derivative hypotheses cover all represented native states of the chosen charts, not only chart centres. This is the intended all-zero content of the current Fredholm and relative universal-onto actions, but must not be claimed from current centre-only declarations without the actual attachment.

A metadata discrepancy remains: the evidence prose of the relative universal-onto and identity-face records still calls parameter-data Open, while parameter-data's current status is Formalized after the reconstruction. The statements and dependency graph, rather than that stale prose, govern the mapping. This is not a manuscript inconsistency and does not justify changing the paper.

## Conclusion for this contribution

The frozen work follows the current identity-at-zero / selected-comparisons-at-infinity homotopy and chooses one parameter inside the preassigned ball. It is not implementing the removed finite-face obligation or the discarded stronger Sobolev acceptance route. It supplies a concrete moving-family reduction and removes standard separability assumptions, while preserving the remaining exact geometric producers. Full-action closure should not be inferred from this narrower application.
