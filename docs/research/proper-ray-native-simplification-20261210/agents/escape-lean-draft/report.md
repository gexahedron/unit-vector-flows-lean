# Half-ray escape draft — uncompiled

The standalone draft is `EscapeCompactDraft.lean`, SHA256 `1e8e7c6a543b8d231bc7878f58f8e741761e78298be9a0102ba024abb0b4388a`, on baseline `82ac107abaf37ef4eb8740863f12d5bd90cf1bfd`. It has exactly two external imports and zero Jain or TauCeti dependencies. No Lean command, compilation, parser/type check, build, provisioning, cache write/copy, network or model consultation was performed. No active blueprint or acceptance record was changed.

## Exact statement and proof

For `c : Set.Ici (0 : ℝ) → X`, where `X` has its original topology and is first countable, assume that for every sequence `s : ℕ → Set.Ici (0 : ℝ)` whose real values tend to infinity, and every `x : X`, the sequence `c ∘ s` does not tend to `x`. Then `c` eventually avoids every compact set as the same half-ray parameter tends to infinity. A second theorem rewrites the conclusion as an actual nonnegative time bound `T` for that same compact set.

Suppose escape from a compact set K fails. For each natural n choose t_n in the original closed half-ray with real t_n >= n and c(t_n) in K. The Archimedean property shows that these times tend to infinity. The pinned `IsCompact.tendsto_subseq` gives a strictly monotone natural-index subsequence along which c(t_n) converges to some x in K. Its times still diverge, contradicting the original exclusion premise. No increasing-time hypothesis on the selected t_n is needed; divergence suffices.

This implication needs no Hausdorffness, uniqueness of limits or continuity of c. Therefore it applies in the requested T2 setting without adding a topology assumption. The premise is exclusion for each sequence and limit, not a new uniform exclusion estimate. The domain retains time zero and all nonnegative times. The theorem does not itself construct a native map, prove continuity/injectivity, or assert `ProperMap`.

## Source and import feasibility

The exact compact subsequence signature is at pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Topology/Sequences.lean:298`. The selected-time divergence is written directly from `exists_nat_ge`, avoiding a third direct import. Public export is explicit through `@[expose] public noncomputable section`, since the pinned Lean module default is private.

A read-only textual import inventory found **2693 source modules**: 909 Mathlib, 1496 toolchain/Lake, and 288 other external package modules. It found no unresolved source, no Jain/TauCeti import, and every old `.olean` path was present in the compatible warm initial-relative-chain-law checkout. The warm and target manifests/toolchain pins match. Every used package HEAD matches the manifest, and all 909 Mathlib source bytes match the pinned Git blobs. This is diagnostic feasibility only: old file presence does not qualify compiled lineage, establish freshness or replace the project acceptance checks.

Exact source bindings: `b4c284506fe2e6181ca80ce4d4c5d0ecb4f293256a47141378244dac02e938cb`. Complete textual import inventory: `144534e917c7554ec049ca7ba234f30340e30f1e7402108608e90f3836c56cbe`. The inventory includes per-module source hashes and direct imports; no binary artifact content was streamed.

## Required before any formalization credit

The generic action remains Open. A later owned contribution must compile the implementation and its independent audit with the pinned controller, qualify the external dependency lineage or rebuild it, enumerate all fresh public/private/generated declarations and exhaustive axioms, verify the exported public heads, and undergo independent original-contract/evidence review. No such checks have run on this draft. The native application must use its same half-ray map and topology and supply this exact exclusion premise from the accepted geometric APIs; the draft does not hide that binding in a stronger assumption.

Intended exported heads:

- `JainFirstDraft.ProperRay.eventually_not_mem_compact_of_no_divergent_sequence`
- `JainFirstDraft.ProperRay.exists_ray_bound_of_no_divergent_sequence`

The proof is source-reviewed mathematics and uncompiled Lean text. Syntax or elaboration fixes may still be necessary; no sorry/axiom/admit/unsafe declaration was inserted.
