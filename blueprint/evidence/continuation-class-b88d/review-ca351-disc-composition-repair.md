# Independent review of ca35 disc-parent composition normalization

Executed source ca35106c3063b8ab3e393a5934d9a1f21e9f5a7a, run48655503891, job149542078895.
Complete diagnostic packet:3c3b97aee90a2825992ca1e11404d9fd22b2c6ae.
Complete raw SHA256:025ddd4882d2ff63d0878ded675e530cf8888d7c9222a311aae9a3b1b724cd4e.

The replacement OriginalDiscParentInteriorJunction blob bf081deda0d234d40e812efc210153fc676e1d98 was independently fetched and compared with executed185a477446128fda15b8e2d36f1b2858ebb34f53. The entire file differs only by adding Function.comp_apply back to the final simp list.

The preceding explicit change is retained. It exposes the target's RadialBelow ratio. The existing hh limit still contains evaluations of orig composed with tau, so the added simplification exposes these applications in hh as well. The original distance, parent scale, parent-height fraction, limit proof and selectors remain literal.

All public theorem propositions, imports and axiom-guard blocks are byte-identical. The current run has one primary type mismatch and one guard cascade, with no warning or actual strict fresh execution. Narrow1f6c and DiscParentZero d0fe compiled clean in this run.

This source-delta review is not compiler acceptance. The 24-origin/33-theorem/25-root scope and every validation control remain unchanged.
