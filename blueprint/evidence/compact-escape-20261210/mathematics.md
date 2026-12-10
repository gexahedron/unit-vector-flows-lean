# Compact escape on the original half-ray

Let X be first countable and let c : [0, infinity) -> X be any map. Assume that for each sequence s_n of nonnegative real times tending to infinity, every strictly increasing phi : Nat -> Nat and every x in X, the sequence c(s_(phi(n))) does not converge to x in the given topology. Then c eventually avoids every compact subset K of X.

Suppose otherwise. For every integer n choose a nonnegative s_n >= n with c(s_n) in K. The real times s_n tend to infinity. First-countable compact subsequence extraction, in the same topology on X, supplies a point x in K and a strictly increasing phi with c(s_(phi(n))) tending to x. This contradicts the supplied exclusion hypothesis. The eventual statement is equivalently an actual nonnegative bound T such that every t >= T avoids K.

The proof uses no continuity or Hausdorff hypothesis. K need not be closed. The selected times need not be monotone: their lower bound by n gives divergence, and compactness supplies the strictly monotone subsequence selector. The bound is chosen after K; no uniform exclusion or uniform compact-set bound is a premise.

The implementation exports the complete original subsequence-exclusion contract directly, together with its bound corollary. There is no new mathematical adapter action. Its only mathematical dependencies are pinned external Mathlib modules. In the chosen native applications, the original same-map exclusion, native topology, chosen witnesses and geometric constructions remain their existing obligations. This generic theorem constructs no native recovery, corrected zero, collar, class attachment or every-tail coverage.

## Accepted formalization

The full public contract is proved by `JainFirst.Analysis.CompactEscape.eventually_not_mem_compact_of_no_divergent_subsequence`; its second theorem reads out an actual nonnegative time bound for the same compact set. Both theorem types retain the original universal subsequence-exclusion premise.

Contribution source `8e342f9580bfc4bb190da0c334ca77a512af7f0f` was independently checked at hosted integration producer `818bc7a947782ee0f68fa9088523a7cf434eecb2`, whose parents are the earlier main `ddc2111f` and that source contribution. Actual PR255 merge is `d9f78364c73ef0cad30deb0d00dab165621400d4`. These roles remain distinct in [acceptance.json](acceptance.json).

Hosted run `48524277770`, attempt `1`, job `149074769662` freshly compiled both owned roots with warnings treated as errors and one worker. Independent reviewers read both complete actual public types and every implementation-origin declaration, including the private generated helper. The audit checks closed/sorry-free/safe/nonpartial declarations and recursive axioms restricted to propext, Classical.choice and Quot.sound. All twelve fresh companions and the authenticated checkpoint inventory were verified. Its external authority is the pinned official Lean installation and official Mathlib cache restore in that same job; no old native cache or receipt is promoted.

Only the existing generic escape action becomes Formalized. Native applications still supply their original same-map exclusion in their actual topology, and all selected geometric, ray, collar, class and coverage obligations retain their own statuses. No new Open adapter is added.
