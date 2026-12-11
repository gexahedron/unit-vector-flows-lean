# Compact escape: original-contract and mathematical referee

**Verdict: ESTABLISHED T2 for the exact proposed original-contract signature.** The primary theorem needs only the given topology and first countability. The compact subsequence returned by the pinned Mathlib API contradicts the exact strict-subsequence exclusion hypothesis directly. The second theorem is the equivalent actual nonnegative tail-bound readout. No extra Hausdorffness, continuity, uniform exclusion or native-geometric premise is needed.

This is the pre-compilation contract review, not acceptance of an uncompiled canonical declaration. Actual complete public types and kernel/axiom records remain for the later compiled-source review. No native collar, boundary-convergence, coverage or ray theorem receives credit from this generic result.

## Provenance

Original active node: `generic-topology--escape-from-unique-limits` at main `61607d9d81dc6be81a988d753e797a2e6d5eaa59` (PR 247). Its exact original record, toolchain/manifest hashes, local draft provenance and pinned source bindings are in `inventory.json`. `audit.py` re-reads those immutable inputs without building or changing Git.

The retained draft `docs/research/proper-ray-native-simplification-20261210/agents/escape-lean-draft/EscapeCompactDraft.lean` has SHA-256 `1e8e7c6a543b8d231bc7878f58f8e741761e78298be9a0102ba024abb0b4388a`. It is still an explicitly uncompiled local source-only draft. This path is not a tracked file in the merged main616 tree; this review binds the retained local bytes directly and does not invent merged/compiler provenance for it. No previous report or source is overwritten.

Only this agent folder was written. No model or subagent consultation, Lean/build, network, download, external job, canonical edit or Git mutation was used.

## Exact required two-head scope

For an arbitrary universe and type X, require precisely `[TopologicalSpace X]` and `[FirstCountableTopology X]`. Let `c : Set.Ici (0 : ℝ) → X`. The primary exclusion hypothesis is:

```lean
∀ s : ℕ → Set.Ici (0 : ℝ),
  Tendsto (fun n => (s n : ℝ)) atTop atTop →
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ x : X, ¬ Tendsto ((c ∘ s) ∘ φ) atTop (𝓝 x)
```

For arbitrary `K : Set X` and `hK : IsCompact K`, the exact conclusion is:

```lean
∀ᶠ t : Set.Ici (0 : ℝ) in atTop, c t ∉ K
```

The second head repeats those same c, hNo, K and hK inputs and concludes:

```lean
∃ T : Set.Ici (0 : ℝ),
  ∀ t : Set.Ici (0 : ℝ), T ≤ t → c t ∉ K
```

The quantifier over compact K remains outside its bound: T may depend on K. There is no common bound for all compact sets and no compactness/Hausdorff assumption on X. There is no continuity assumption on c and no separately supplied divergent-time selector. The time bound is actually nonnegative by its subtype, not an arbitrary possibly negative real bound silently substituted for the half-ray statement.

This is the exact original node: every divergent time sequence, every strict subsequence and every candidate limit in the original given topology. The original node's native-application assumptions remain obligations of consumers; they are not hidden premises or conclusions of this generic theorem.

## Complete proof

Suppose eventual avoidance fails for one compact K. Negation of eventual nonmembership says membership is frequent along the same half-ray. For each natural n, use `Filter.frequently_atTop` at the actual nonnegative time n to choose s(n) with n ≤ s(n) and c(s(n)) ∈ K. These are times in the original domain and points of the same original function c.

The real values of s(n) tend to infinity. For any real T, choose a natural N with T ≤ N. For every n ≥ N, T ≤ N ≤ n ≤ s(n). This is exactly `Filter.tendsto_atTop`.

Apply the pinned `IsCompact.tendsto_subseq` to the sequence c ∘ s, all of whose terms belong to K. It returns x ∈ K, a strict map φ : ℕ → ℕ, and convergence of `(c ∘ s) ∘ φ` to x. Apply `hNo s hsTop φ hφ x` to this very convergence. That is the contradiction.

There is no need to prove a new time-divergence statement for s ∘ φ, transport to a new direct-no-limit predicate, choose a different function, select another subsequence, or prove convergence in a second topology. Definitional function composition, or a harmless `Function.comp_assoc` normalization, matches the actual returned subsequence type.

The second head is `Filter.eventually_atTop.1` applied to the primary conclusion. It adds no theorem-strengthening premise and no new analytic result.

## Difference from the retained draft

The uncompiled draft states hNo using only the complete divergent sequence rather than an explicit strict-subsequence quantifier. Since hNo universally quantifies all divergent sequences, its formulation is mathematically equivalent: composing a divergent sequence with a strictly increasing natural map remains divergent. The draft therefore inserted that composition argument when consuming the compact subsequence.

The proposed primary theorem is preferable here because it literally matches the original active contract and consumes `hK.tendsto_subseq` directly. No separate adapter head is required. The exact two-head module need not export either predicate conversion or additional topology/native wrappers.

## Pinned Mathlib API and hypotheses

The repository locks Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. I read the installed root checkout at exactly that Mathlib commit and checked the cited source bytes against the pinned Git blobs; the inventory contains full SHA-256 and Git blob identifiers for all six bound files.

`Mathlib/Topology/Sequences.lean:298` states:

```lean
theorem IsCompact.tendsto_subseq
    {s : Set X} {x : ℕ → X} (hs : IsCompact s)
    (hx : ∀ n, x n ∈ s) :
    ∃ a ∈ s, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)
```

Its enclosing context has `TopologicalSpace X` and `FirstCountableTopology X`; there is no T2 instance. It uses `IsCompact.isSeqCompact`, whose same-context proof extracts the compact-set cluster point and the first-countable subsequence. Thus even a nonclosed compact K in a non-Hausdorff first-countable space is permitted.

The other exact ingredients are `Filter.frequently_atTop` at `Order/Filter/AtTopBot/Basic.lean:83`, `Filter.eventually_atTop` at line80, `Filter.tendsto_atTop` at `AtTopBot/Tendsto.lean:62`, and `exists_nat_ge` at `Algebra/Order/Archimedean/Defs.lean:67`. The retained draft's Real.Basic import provides the real Archimedean instance through the pinned import closure. These are source/API bindings only; no local Mathlib recompilation or new binary qualification is claimed.

## Quantifiers and degenerate cases

- K may be empty; its avoidance is automatic and no nonemptiness premise is added.
- X need not be inhabited as a typeclass. If X is empty, the supplied function from the inhabited half-ray cannot exist, so the implication is vacuous in that case.
- The selected s(n) need not be monotone or distinct. Only their actual real values tend to infinity. Strict monotonicity belongs to the subsequence index φ returned by compactness.
- No uniqueness of a putative limit is used inside the generic result. Native consumers may derive exclusion from designated-limit uniqueness, but this theorem assumes exactly the displayed no-subsequence-convergence proposition.
- No uniform limit point, subsequence, exclusion neighborhood, rate or bound is chosen before the compact set or arbitrary divergent sequence.
- The bound covers every real half-ray time beyond T, not merely natural times or some selected later sequence.

## Same-function native domain shift

An old raw recovery curve may have domain `Set.Ioi N` for any real N. Define the half-ray input by the literal shift

    R(t) = N + 1 + t,     c(t) = g(R(t)),     t ≥ 0.

Then R(t)>N for every t≥0. Divergence of real t is equivalent to divergence of R(t); no physical-map or normalization change occurs. Every old R≥N+1 is represented by t=R−(N+1). A nonnegative bound T supplied by the theorem therefore yields the original physical bound R0=N+1+T, and for every original R≥R0 the same point g(R) avoids K.

This is only domain translation. It introduces no injective ray, quotient, new representative, geometric adapter, parameter-dependent datum or identification of different topologies. Consumers still must prove the exclusion hypothesis for the exact raw recovery and original interior topology on that same divergent sequence and strict subsequence, using their retained raw face convergence, true interior reading and distinct-tag uniqueness. The generic theorem does not prove any of those native inputs.

## Later declaration review boundary

The canonical implementation should expose exactly the two theorem heads above. The later actual compiled review must check their complete elaborated public types, closed hypotheses and recursive axioms, including every originating declaration and any private/generated helper. It must not silently add T2, continuity, a common compact-escape modulus, or a separately supplied stronger native criterion. Until those checks occur, this report gives original-contract and mathematical approval only; the active node remains Open.
