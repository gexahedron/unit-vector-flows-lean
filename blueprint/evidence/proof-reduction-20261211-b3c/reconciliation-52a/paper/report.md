# Semantic reconciliation of the two reviewed papers

Inputs: our reviewed commit `3326f87a9`, latest main `52a746cb` (PRs #311/#312), common base `955a0083`. All inputs are read via `git show`; the conflicted canonical worktree is not parsed or written. No Git mutation or compilation performed.

## Proposed result

`merged.tex` is a cohesive source based on our complete 81-page reviewed edition, with all substantive peer additions retained and two necessary scope corrections. SHA256: `87441e11d087f987f5d30b7b25a97c9823fc4f9648e03e0d284a648826898b5e`.

The reproducible `merge_paper.py` reads only the three exported temporary inputs and writes the proposed source, review receipt and `ours-to-merged.patch` under this temporary directory. It asserts preservation of all labels, bibliography keys and the exact established margin-selection preamble.

## Peer additions and their preservation

| Novel peer content | Treatment in merged source |
|---|---|
| Initial common weight chosen with `0<delta<1`, below all original spectral/decay caps, before selected members/parameters | Retained verbatim after the initial curvature allowance. The later vertex-family weight choice also retains the peer's explicit `delta<1`. It is an initial cap, not a downstream reweighting. |
| Weighted scale estimate `exp(delta abs(s)) alpha(T) <= exp(delta C) exp(-(1-delta)T)` on fixed-width translated windows | Retained verbatim. This is a genuine precision improvement for relative-parameter residual decay and must not be discarded as duplicate prose. |
| Exact local equation-passage hypotheses: bounded native energy, full chords, shifted coefficient/track convergence, supplied finite concentration set and eventual energy below one original threshold | Included explicitly in the merged local convergence paragraph. |
| Strict threshold margin `hbar <= epsilon_SE/2` chosen initially | Preserved as an initial inequality alongside our explicit graph-energy threshold cap. The same chosen hbar is used throughout; no post-extraction lowering. Our graph-energy comparison and the proof that graph masses stay strictly below their thresholds remain. |
| Finite/infinite neck and offset classification with `ell_n=a_n+tau_n`, `r_n=a_n-tau_n` | Included explicitly, with actual affine relative parameter and original selected member limits. |
| Frozen-parameter graph maps, fixed auxiliary complex coordinate, exact graph almost complex structure, fixed real-axis product Lagrangians, compact taming form and physical readback | Included as displayed formulas and the compact tame/elliptic argument. This adds useful precise information beyond our shorter earlier paragraph. |
| Every locally uniform limit has all chart derivatives along the given value-convergent subsequence | Retained via the derivative-failure subsequence/refinement contradiction. This is not weakened to existence of one smooth subsubsequence. |
| Explicit preglue formula with the original cutoff and common chart; larger buffered band; source/target containment, seams, boundary traces, literal exterior formulas, compactified full ends and finite common threshold | Included as a single composition pregluing paragraph, followed by our correction/native-index/local-branch proof. |
| Compactness requires extraction, removal of singularities, complete chords, energy and class conservation, beyond local equation passage | Added explicitly at the start of the compactness assembly, retaining our matching, topology and every-tail arguments afterward. |

## Required corrections to a literal peer paste

1. The peer local-passage regime classification says that every gap escaping the two transition centres has the exact autonomous equation. This is true for the moving cylinder, but the compact fixed-boundary relative family's perturbation on a bounded middle source window is only **scaled to zero**. The merged source retains the actual affine parameter there and its smooth coefficient limit, and asserts exactness only outside its fixed relative support. This preserves the actual compact family rather than silently replacing it by its baseline.
2. The peer preglue paragraph assumes zero endpoint Hamiltonian and hence a constant common chord. This applies to the moving cylinder; the compact fixed-boundary comparison endpoints can have nonzero Hamiltonians. The merged source keeps the explicit formula for the moving case and applies it in the original straightened chord-flow coordinates for compact comparisons, restoring the same flow afterward. Its exterior formulas remain the original physical translated maps and the full possibly nonconstant chord is preserved.
3. The peer half-small-energy threshold alone does not display our actual graph-energy comparison constants. Both initial caps are retained. The local physical mass and graph mass therefore each have a strict margin, including when strip energies approach the retained hbar from below. This is an initial choice within the original threshold construction, not a reselection after extraction.

## Our mathematical content retained

The source keeps all our additions outside the three overlapping prose blocks: actual nonzero residual offsets; uniform nonlinear bounds; source-independent homotopy continuity through local fixed-neck equations and the frozen phase; same-map operator comparisons and corrected derivative index calculations; separate coefficient class attachment; disc and homotopy jet arguments; complete chord matching; unbroken compactified-map convergence; whole-square preglue closeness including compact-middle and sigma-shear cases; exact inverse-coordinate/value-uniqueness reconstruction; and peer-derived collar topology with every original physical tail.

It also retains the previous final scope repairs: no coefficient-class-to-Maslov inference, no assumption of state-only invertibility at end breaking, no discarded actual increment or centre residual, no need for H neck-source gauges, no new phase on the central component, and the bounded varying almost complex structure argument for compact end-breaking finite energy. The unused H dual-norm/source-gauge observation remains removed.

## Labels and reference bindings

Direct structured comparison of `blueprint/math-references.json` at `955a0083` and `52a746cb` finds:

* No new reference keys, search phrases, texLabel fields, location/note content or external reference/source changes. Manuscript page ranges, edition, page count and source/PDF hashes changed.
* Exactly two node bindings removed: `continuation-homotopies--composition-preglue` and `continuation-homotopies--parameter-equation-passage`. Composition preglue is already retired in our branch. Parameter equation-passage is still present in our 3326 graph/bindings, although our paper already contains a mathematical treatment, so the peer retirement is novel metadata progress that must be preserved: merged expectation 634 nodes / 609 Formalized / 25 Open, versus our 635 / 609 / 26. Do not restore either peer retirement or count composition preglue twice.
* No new or removed TeX labels. All 79 labels occur in the base, peer, ours and proposed source. The bibliography key set and full citation/margin preamble also agree.

Thus all 88 manuscript searches still have the same legitimate phrases and labels. They must be matched and reindexed after the actual merged PDF build, not copied from either prior pagination. No phrase/context patch is currently proposed. The heading `Composition pregluing and correction` has no dedicated canonical search binding, so adopting the peer's clearer heading changes no search contract.

## Rebuild and reindex required

**A fresh merged-source build is mandatory**: this source contains both branches' mathematical prose and the selected initial weight/threshold refinements. Neither the old 78-page main PDF nor our old 81-page PDF represents it. Keep the same preamble, fonts and citation mechanism. Recheck labels/citations, all 88 reading searches, external references, overfull boxes, page bounds and changed-page rendering.

`reindex_review.py` is prepared for this next review, with baseline `52a746cb` and its exact `proof-reduction-3282-equation/paper/{compiled-labels,build-provenance}.json`. It fetches those manifests and the exact peer PDF/TeX bytes from that Git base and checks their hashes; it never recompiles the baseline or writes canonical files. Run it only after the parent has resolved canonical metadata and produced a final merged PDF/AUX/log. Its baseline differs intentionally from the preceding 955-based review.
