# Selected-stage relative index: exact-source referee

**PASS at independent mathematical and retained-witness contract source-review level.** Reviewed all 92 lines of `JainFirst/Pairwise/NativeSelectedStageRelativeIndex.lean` at SHA-256 `308e196d16de02636a47e3c037837fba458b2245d84197accdd3c4b5022abeb2`. This source fully supplies the current `local-index-gluing--proper-stage` action. Compilation, exported-origin/axiom checks and artifact acceptance remain separate requirements; this report alone makes no blueprint status claim. The referee performed no compilation, Git operation or canonical-source edit.

The contract currently asks for every actual component and same-ended reference strip of the selected member: the index difference of their retained full derivatives equals the native Maslov evaluation of their original signed class difference. It requires the same member, original positive weight, complete chord paths, original classes and selected physical sections. The accepted producer `nativeSelectedStage_selectedSection_index_sub_eq_maslov` in `NativeSelectedStageFixedIndexEnergy.lean` (SHA-256 `27a36d5b2645945247c9d06511fa9c047c9d0478e0f2dd461366555d00577956`, lines 77–156) already establishes the unconditional formula for the retained linearizations. Its accepted normalization compares those exact operators directly; no separate geometric normalization premise is needed here.

## Actual derivative consumer

`nativeSelectedStage_chart_index_sub_eq_maslov` (51–67) quantifies every `OrdinaryStageFamily`, every unchanged `δ` with `StageWeight`, every stage `s ≠ ∅`, and arbitrary actual strips `u,v` with the identical full ordered original chords. Thus a component and any actual same-ended reference are covered without regularity or nonstationarity assumptions.

The compared operators are literally `fderiv ℝ (selectedSection … u).chart.sectionMap 0` and its `v` counterpart. The explicit `hDu` and `hDv` use each of those same sections' own `hasFDerivAt.fderiv`; their targets are the corresponding retained `.linearization`. Rewriting these equalities and applying the accepted producer preserves the original member, Hamiltonian/J, branes, frames, moving planes, weight-δ completed domains and chord paths. No new section, operator or smaller weight is chosen, and no arbitrary chart-index invariance or supplied numerical index identity is assumed. The index is the full unsliced derivative index.

## Original classes and common disc witnesses

`nativeSelectedStage_chart_index_sub_eq_disc` (72–90) obtains `a,b,hClass,hMaslov` once from `exists_mixedStage_discClass_difference G φ u v`. It returns those identical witnesses for both conclusions: the literal original class difference is the lower-vertex disc plus the upper-stage disc, and the actual retained derivative-index difference is their Maslov sum.

The labels and signs are unchanged: lower `false` corresponds to `none`, upper `true` to `some stage`, and both conclusions retain the order `u.polygonClass - v.polygonClass`. The proof composes the first consumer's equality with that same decomposition's `hMaslov`; there is no second disc selection, negation, inverse-character convention or real cast.

## Scope

The result fully closes the present relative-index attachment contract, subject to the separate strict/audit acceptance. It does **not** close `local-index-gluing--proper-stage-recovered-index-two`: no recovered physical map, sewn-class addition, absolute reference index, index-one component assignment or resulting absolute index-two calculation is constructed here. The protected empty stage remains explicitly excluded; a chordless final stage is already vacuous in the accepted retained-section producer. No mathematical node, dependency or layout file was changed by this review.
