# Manuscript correspondence of the seven-source composition preglue

## Finding and exact paper

The candidate supplies the concrete preglue and the native finiteness deduction used by the paper's continuation argument. Its mathematical source contracts correspond to that argument. No manuscript amendment is indicated by this review. Complete new-source compiler, fresh-build and executed-Audit acceptance is still pending.

This note uses the paper read at main commit **188fe6093c418124f56034e20da6e59f71b024e6**:

- File: paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex.
- Git blob: 989aa144cb30cfc23a40119ad34f10212b403f1c.
- SHA256: 63c5fdce4fa3d0c79533dab36b26072ad22fa229257c98acdb7dcdda53d7ab66.
- The paper subtree remains d4115ab3ea447dacedddc33283a721959c081723.

The principal location is §3.1, **subsec:cobordism**, in the proof of **prop:cone**. The final continuation paragraphs pass from energy bounds and compactness through regular zero-dimensional moduli to breaking/gluing and inverse chain maps. The manuscript does not give a separately labelled preglue theorem, an explicit ordered-extraction record, or a displayed uniform neck cutoff. The Lean files make those intermediate requirements precise. [Paper: §3.1 and Proposition](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1040-L1179); [final continuation argument](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1437-L1449).

## Original carriers, parameters and index

The paper defines the compactified strip by adding the two asymptotic intervals. The formal carrier consequently retains complete chord paths. A composition pair contains every full intermediate chord z and actual native continuation solutions on the two selected comparisons. Its positions are fixed by the translated comparison windows. There is one neck parameter and no independently chosen longitudinal phase. In the repository's constructor convention, the left strip has input/output z,x and the right strip y,z; their geometric outer ends are x at negative infinity and y at positive infinity. [Compactified domain](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1052-L1055); [paper's geometric end convention](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L782-L787).

At **eq:relative-index-area**, D is the derivative in the map variable with external parameters fixed. In §3.1 the collar straightening retains the original parametrized end paths and boundary-plane identifications, and its fibre maps preserve Fredholm index. The new OriginalRegularIndexAt therefore selects the chart and state from the actual original regularity witness and compares that identical derivative with the original geometric index. Agreement is required on the whole native fibre. The original Fredholm weight is retained; no weight or chart is reselected to force index zero. The explicit weighted-space/chart bookkeeping is a formal refinement of the manuscript's analytic setup. [Fixed-state derivative and relative index](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L727-L739); [moving collar and index comparison](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1332-L1355).

The original action already retains the selected regular comparison members. The accepted `exists_oneParameter_for_paperContinuations_mem_ball` chooses the common regular parameter upstream for fixed `PaperContinuation.selectedMoving` problems; its `SelectedMovingFamilyRegular` conclusion supplies every full native fibre's exact `NativeRegularAt` witness. The new application specializes its generic model to that producer's original Jet and canonical instances and retains each already chosen component parameter. There is no new regularity or parameter-selection obligation among the four unresolved suppliers. The exact supplier/context review is preserved in blob 17f0bfda9c0918799f4adb818423ed6d7e1f906c. [Accepted selector](https://github.com/gexahedron/unit-vector-flows-lean/blob/d4f0fa81c600e4fc37aa26d9a4ba3e91ec436cec/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean#L138-L158); [full native moving regularity](https://github.com/gexahedron/unit-vector-flows-lean/blob/d4f0fa81c600e4fc37aa26d9a4ba3e91ec436cec/JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean#L399-L432).

## Same extraction and the finiteness deduction

The **Fixed-index energy bounds** paragraph, **eq:fixed-index-energy**, **eq:continuation-energy**, and the moving collar calculation provide the paper's route to one bound on each complete fixed-end, fixed-index continuation fibre. SelectedLimits keeps precisely that quantifier order: the bound covers the whole fibre before a sequence is chosen. Its three positive extraction thresholds come from the already proved retained cylindrical ordered-level theorem before chords, sequences or budgets. [Energy identities and continuation counts](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L818-L895).

For each actual sequence, the selected packet retains the original level count, family, refinement, concentration set, central map, energy budget and residual statements. Exclusion and convergence are applied to that same packet. The subsequence is exactly its retained strict subsequence, and its limit belongs to the same full native index-zero fibre, with convergence over the entire compactified square. These records implement the compactness input used in the final §3.1 paragraph; they do not assert new compactness from the existence of a record.

NativeFiniteness then performs the deduction implicit in the paper. Surjectivity and zero index isolate the actual fixed-state zero by the existing Fredholm isolation theorem. The same retained zero homeomorphism transfers that isolation to the original native map space at the identical parameter. If the full index-zero fibre were infinite, an injective sequence would have the supplied convergent subsequence; isolation at its same-fibre limit would make it eventually constant, a contradiction. Application assembles this argument for both original component fibres. Its final input record has no Finite or sequential-compactness premise.

## Literal preglue and uniform threshold

The paper's **Uniform curvature along the relative homotopies** paragraph fixes the selected parameters b+ and b-, translates their original families by the neck, and places the decaying relative addition in H(T,c). The first four implementation files retain those exact components. Flow coordinates are chosen at their same full common chord, and the physical splice preserves both complete outer chord paths and both original boundaries. [Relative family and fixed selected members](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe6093c418124f56034e20da6e59f71b024e6/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1375-L1400).

The native pointwise theorem applies to every matched pair. The uniform specialization uses every full outer/middle chord and both complete zero-index component fibres. Original chord finiteness and the newly assembled native finiteness make that full dependent-sum carrier finite. A finite maximum of pointwise thresholds, enlarged to at least two, gives one threshold before any pair or larger neck is chosen. This construction supports the paper's finite breaking/gluing argument without claiming the later correction or inverse theorem.

For the repository's cutoff convention, both entire windows [-tau,1-tau] and [tau,tau+1] retain their literal translated component formulas. The splice [-1,1] lies in the same autonomous middle region for tau at least two. The relative addition changes the residual of this same map; the preglue is not asserted to solve the equation. This respects the paper's fixed selected parameters and relative-family formula.

## Four remaining original suppliers

| Existing obligation | Exact conclusion still supplied |
|---|---|
| cylindrical-comparison--actual-index-attachment | The identical original represented state derivative has the fixed geometric index. |
| continuation-maps--fixed-index-energy | One energy bound on the entire original zero-index fibre. |
| continuation-maps--index-zero-single-level | The same selected packet has zero escaping levels and no concentration point. |
| continuation-maps--unbroken-limit-convergence | That same packet and subsequence converge uniformly on the full square to the original same-end zero-index fibre. |

These obligations already lie in the surviving dependency closure. Native regularity, the original zero homeomorphism, retained ordered extraction and chord finiteness are reused. The retired finite-counts action is not restored: its mathematical conclusion is now derived inside this consumer from the actual surviving suppliers. The current three direct needs—endpoint-compactness, index-zero-single-level and unbroken-limit-convergence—remain unchanged. The historical occurrence of finite-counts in the preserved assumption text does not create a new active node.

## Exact source and acceptance boundary

This review binds Generic 0f39ec88113450d4bb8c850d68e0d62434c2cf8d; Tracks e458459303718dd7d1df54b309fe720cdb4c3e75; Selected 8b18948e08a3173d43994f243bafca73e9c96500; Main 3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1; NativeFiniteness 2ad8e1734b2ab3196261c592d16863226d4ee865; SelectedLimits 5a23f67d2d0d774d8b3a0b7fe19cfe147cd44870; and Application 96278397fe68ea3eab9e3d311743d219fd101d74. Expanded Audit 10a15b9186c9e6a6badefbe9bbbbc7772e7f5d3d covers 54 explicit heads and every actual-origin private/generated declaration.

The original four implementations have qualified diagnostic passes and earlier standard incremental passes. NativeFiniteness2ad8 has a separately reviewed strict local diagnostic pass. Those facts do not certify the complete seven-source application. No complete current standard fresh result or executed 54-head type/body/recursive-axiom audit has been accepted for this candidate set. Compiler repairs require exact renewed source review, and final acceptance requires the actual complete emitted contracts and authenticated standard receipts. This note edits neither the manuscript nor any blueprint status.

This revision binds the unaccepted hosted candidate d4f0fa81c600e4fc37aa26d9a4ba3e91ec436cec. The three narrow repairs qualify the existing Floer residual domain, make the same native finite-lemma arguments explicit, and reject readable-printer diagnostic fallbacks in the Audit. None changes the mathematical statements or the four supplier scopes. Current complete fresh execution remains required.
