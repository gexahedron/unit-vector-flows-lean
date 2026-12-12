# Forest eighth retry: original ready-cut and root-window proof repairs

Status: source-only candidates following the complete a349 normal-build failure. No compilation or stage acceptance is claimed.

Machine delta and exact source/header checks: `8e262ceb7376a04743f1d852cbecac2f757e0a75`.

## Observed execution

Source `a3492f0be0d14dac68662aea4504881d12eef43b`, run 48766651866 / job 149919965743 / attempt 1 failed during the normal build. Complete diagnostic packet `8027ceaf02e696bdd6075361fa228a7465764601` and canonical terminal manifest `57e0239447b2e86adc43b06b763200495d6f2ce0` identify these exact source blobs. The strict phase did not begin.

## OriginalCoefficientReadyCutUpdate

Old `cdd50c2747fb67dc51462211d058cd707f8e8565`; candidate `780713557056be7c421829c007fef709c005e258`.

All four public theorem headers and all three private theorem headers remain byte-identical. Imports, section variables, options, axiom guards and all class-state fields retain their original meaning. No material definition is changed.

The proof normalizes the literal composed clock with `Function.comp_apply` before applying lower, upper and sphere cut estimates. At the three exterior sites, it first transports the existing outside-cut hypothesis to the already proved literal edge (`some false`, `some true` or `none`), then applies the same exterior theorem at that edge. This avoids rewriting a dependent match over an edge and its outside-cut proof. The original outside hypothesis is retained; it is not replaced by an extra assumption.

The sphere proof explicitly presents the refined square as the original square at the selected subsequence before rewriting its exact exterior equality. The actual square, class increment, retained frontier, end paths, additive error and strict clock remain unchanged.

Reported warning fixes use the current conditional theorem names, reduce literal true branches, omit the unused literal-none simp argument and use the reported direct simp form. All twenty textual replacements are recorded with offsets; applying the exact inverse reconstructs the whole original source.

## OriginalRootCutLevelWindows

Old `9591f3a62a7d750eafa9e95cdc4a94caace88ede`; candidate `9f8635cc22d9930d177c7b0fade0e5f7d8e8385c`.

Both public theorem headers are unchanged. The norm estimate adds the same center-distance term using `add_le_add hDist (le_refl ...)`, avoiding the observed mismatched one-sided addition lemma. The inverse coordinate equivalence is spelled out as `Complex.equivRealProdCLM.symm` because the parser treated the notation prefix `L.symm` as an unknown identifier. The physical support, level centers, finite common radius, all root cuts and every original subsequence remain identical.

These are two proof-body edits only, with a complete forward/inverse check. Independent review and an actual normal/fresh run remain required. The full conservation action remains Open.
