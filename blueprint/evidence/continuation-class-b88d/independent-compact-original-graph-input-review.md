# Independent review: actual compact identity graph and terminal disc closure

## Bound source and scope

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalGraphInput.lean`, Git blob `ac8e4c161556c6d62b06c781a9f2e45b0a6e3066`, in full. It declares five public theorems, one private theorem, and five public axiom guards. This is an independent source-contract and mathematical review; no successful Lean elaboration or fresh audit is asserted here.

**Result: pass.** No mathematical correction or public-contract change is requested. The source constructs genuine graph inputs and terminal disc closure from the original compact comparison data. It does not assume a target-image estimate, residual-mass exclusion, class identity, or extra local equation.

## Exact primary sources read

| Primary module | Git blob | Relevant contract |
| --- | --- | --- |
| CylindricalBubbleExtractionCore | bbd0787d96bc2b76c54f74d91fb0fb31d9fcfd1e | selected_bubble_graph_input, including native equation/density on the full real-product source window, actual confinement, and graph tameness |
| CylindricalBubbleExtractionPhysicalCore | 45667d0867c209098492ec91a5e84d6d8daacbd4 | SelectedDiscClosure, with exact physical map, area, infinity mark and compact confinement |
| BoundaryFixedDisc | 4f324a8697243e08996f2033251ad1d323f72801 | fixed_boundary_disc_of_physical_graph |
| CompactBubbleExtractionCases | e7c04206262eba548bee41313c4685299418b49a | original compact native data and actual fixed-brane extraction pattern |
| CompactBubbleForestLevels | 4673b8327eb9bf78dd0f2eac5c831f5a085d143c | literal zero index, signed end packets, and CompactForestLevelReadback.datum |
| CompactBubbleAllSiteExtraction | c4576d7722bea16608b7243b91a9d577f17dbece | CompactActualForestPacking, sequence_exact and the two original refinements |
| SelectedWindowsNativeData | c1e976c6bca0e78359bb2150196aca937447f5ef | selected_bubble_central_native_data and selected_bubble_native_data_at_exact_end |
| CompactSelectedWindowsSource | 0ce6e3bdfd6ae8fa1edc08a9a5c85fd97bfe1ee1 | exact negative/positive collar conventions used by the same compact family |

## Contract checks

1. **Full source window.** The private producer receives the genuine equation and density on `OpenC ∩ L ⁻¹' closedBall q 1`, exactly the set needed by the generic graph-input builder. It does not infer this set from the complex unit ball in `CompactBubbleLocalDatum`. Compact target confinement is the actual whole compact target; identity gauge leaves every original selected map unchanged. Horizontal graph structure and vertical tameness come from the established physical-graph theorems.

2. **Central and signed sources.** The central theorem applies the exact original equation with zero shift, on any supplied original sequence. For an escaping level, membership in the real-product closed unit ball gives `|z.re-q.1| ≤ 1`. The original negative clock eventually satisfies `a ≤ -1-q.1`, hence `z.re+a ≤ 0`; the positive clock eventually satisfies `a ≥ 2-q.1`, hence `1 ≤ z.re+a`. Those are the literal exact collar regions of the compact family. No globally autonomous prelimit map is substituted.

3. **Same level packet.** The all-site theorem uses the actual `W.ordered.zeroIndex`, literal zero centre, and the existing `W.datum` definition. Every other level uses its own original sign and escaping packet. It neither reconstructs the level packet nor chooses another selector.

4. **Same actual maximum and clock.** The `CompactActualForestPacking.identity_graph_input` theorem uses `A.sequence_exact` and refines the original graph input first by `A.τ`, then by `A.retains.select`. Its target shift is exactly `W.ordered.centre i ∘ A.τ ∘ A.retains.select`, and its sequence is exactly `A.packing.subsequence`. This matches the existing native-window and local-datum refinement order.

5. **Actual fixed-brane terminal closure.** CompactRemovalBraneAt supplies the original smooth compact Lagrangian embedding and its exact range. Compactness makes that range closed. In identity gauge the graph source projection and CR equation are precisely the hypotheses of `fixed_boundary_disc_of_physical_graph`. The graph-product trace is recovered using the constant source coordinate and the original target trace. The conclusion preserves the same physical half-plane map under the Cayley parametrization, its literal area, positive/nonconstant disc, infinity mark in the original brane, and compact target confinement. The source does not introduce an abstract disc-closure premise.

## Public inventory

- compact_central_identity_graph_input
- compact_signed_identity_graph_input
- compact_all_site_identity_graph_input
- CompactActualForestPacking.identity_graph_input
- compact_identity_selected_disc_closure

All five are in namespace `JainFirst.Unconditional.ContinuationBubbles`. The private helper is `compact_identity_graph_input_from_real_window`. There are no public definitions or structures in this source.

## Acceptance boundary

This discharges the compact analytic graph-input and fixed-label terminal-closure prerequisites needed by the original-atom argument. It does not by itself prove attachment coverage, whole-domain convergence, or forest class conservation. Compilation, exact-origin type/body checks, and recursive axiom validation remain required before executable acceptance.
