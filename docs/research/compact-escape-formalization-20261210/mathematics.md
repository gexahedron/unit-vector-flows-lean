# Compact escape on the original half-ray

Let X be first countable and let c : [0, infinity) -> X be any map. Assume that for each sequence s_n of nonnegative real times tending to infinity, every strictly increasing phi : Nat -> Nat and every x in X, the sequence c(s_(phi(n))) does not converge to x in the given topology. Then c eventually avoids every compact subset K of X.

Suppose otherwise. For every integer n choose a nonnegative s_n >= n with c(s_n) in K. The real times s_n tend to infinity. First-countable compact subsequence extraction, in the same topology on X, supplies a point x in K and a strictly increasing phi with c(s_(phi(n))) tending to x. This contradicts the supplied exclusion hypothesis. The eventual statement is equivalently an actual nonnegative bound T such that every t >= T avoids K.

The proof uses no continuity or Hausdorff hypothesis. K need not be closed. The selected times need not be monotone: their lower bound by n gives divergence, and compactness supplies the strictly monotone subsequence selector. The bound is chosen after K; no uniform exclusion or uniform compact-set bound is a premise.

The implementation exports the complete original subsequence-exclusion contract directly, together with its bound corollary. There is no new mathematical adapter action. Its only mathematical dependencies are pinned external Mathlib modules. In the chosen native applications, the original same-map exclusion, native topology, chosen witnesses and geometric constructions remain their existing obligations. This generic theorem constructs no native recovery, corrected zero, collar, class attachment or every-tail coverage.

## Checked source and evidence scope

Source commit: 8e342f9580bfc4bb190da0c334ca77a512af7f0f.

- JainFirst/Analysis/CompactEscape.lean: SHA256 5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae.
- JainFirst/Analysis/CompactEscapeAudit.lean: SHA256 e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690.
- The unique contribution manifest names one action and the two owned implementation/audit roots. There are no nonowned Jain/TauCeti imports.
- The source-qualified local fresh run1796898120307960000 compiled both roots with warnings treated as errors, one worker and 4096MiB. Exact source, compiler, config, imported files, produced files and logs are recorded in local-source-qualified/.
- The exhaustive actual-origin audit observed two public theorem heads and one private generated lemma. Both full public types are polymorphic and independently definitionally compared with the original contracts. Every implementation declaration is safe, nonpartial, closed and sorry-free; recursive axioms are restricted to propext, Classical.choice and Quot.sound. Audit-local metaprograms receive no implementation credit.

Independent original-contract/type/axiom and artifact reviews must be recorded before blueprint acceptance. The earlier uncommitted-source run is historical diagnostic progress, not the current source-qualified receipt. The packages-only APFS seed is explicitly unqualified and contains no project outputs. No acceptance follows from a seed, cache hit or source-stage proposal alone.
