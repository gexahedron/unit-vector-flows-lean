# Independent analytic contract review

Reviewed the source snapshot recorded in `analytic-review-source-binding.json`.
This review concerns the analytic reduction in the original completed source.
It does not accept the full continuation-recovery action or a later source revision.

## Findings

- `Slice` proves that restriction of the original nonzero real phase covector to the full operator kernel is a linear equivalence with the real line. Bijectivity of the operator on that same phase kernel gives full surjectivity. Finite kernel and cokernel then give Fredholmness and index one. There is no Fredholmness, kernel-dimension or index premise hidden in this argument.
- `Estimate` obtains the derivative bound `norm (A - L) ≤ 2 * C * norm x` directly from the original two-point quadratic remainder estimate and differentiability at an interior state. It shrinks neighbourhoods of the point; it does not assume compactness of an infinite-dimensional ball or an independent derivative estimate.
- `Perturbation` restricts the actual operator difference to the unchanged phase kernel. Restriction does not increase its norm, and the supplied original sliced inverse yields invertibility when its bound times the full perturbation norm is below one. It then applies the preceding full-kernel argument. No Fredholm-index continuation hypothesis is assumed at the corrected state.
- `RightInverse` constructs the slice equivalence from the original full-source right inverse and exact range equality. Its inverse is literally the supplied map with codomain restricted to the phase kernel. Reinclusion recovers the original map as a continuous linear map, and its operator norm is unchanged. The included-inverse wrapper carries the original full-source norm convention into the generic perturbation theorem without adding a bound.
- `Uniform` uses the supplied common exponential correction bound to choose one later neck. It permits the completed spaces to depend on both the breaking and the neck and never selects replacement corrections.
- `Framed` applies those results to the literal `FramedSectionAt.sectionMap` derivative. Its nonlinear control comes from the existing fixed-coefficient radius and quadratic estimate; the datum, weight, boundary tracks, frame and centre residual are retained.
- `Family` retains the supplied `BreakingFrameFamily`, its phase restrictions, sliced inverses and correction states. The only new choice is a larger neck threshold. Its finite-family lemma combines existing tails without changing the families. It does not construct the upstream physical phase, inverse or correction family.

- `Recentered` identifies source translation with the derivative at the original correction and proves the physical-residual formula in the literal recentered tube. It uses no assumed derivative conjugacy.
- `NativeIndex` consumes the proved equality between the actual recentered coefficient linearization and the original framed derivative. Its fixed and family conclusions concern that coefficient section at the literal recovered map. The original native map and full end jets are explicit inputs.
- `OriginalInverse` threads the original full-source inverse, exact phase kernel, operator-norm bound, frames and corrections into those fixed and family native conclusions. Its internal equivalence is the explicit codomain restriction from `RightInverse`; it does not select a replacement inverse.

The analytic statements are mathematically sound under their displayed hypotheses.
In particular, none replaces the desired index conclusion with an input of the same kind.
The pointwise result is stronger than a zero-only statement: every sufficiently small state has the displayed full index.

## Exact remaining geometric obligation

The full blueprint action also asks for the index of the original retained native continuation chart at the literal recovered map. A fixed-datum recentered tube alone does not provide that chart. `RetainedNativeChart` includes the original parameter-family extension, state and parameter derivatives, joint surjectivity, coefficient realization, physical residual, native-core recovery and zero-set homeomorphism. The final implementation must construct those original data or prove an actual derivative comparison with an existing original chart. Equality of zero maps, or onto-only chart transfer, does not establish index equality.

The analytic reduction must therefore not be used by itself to mark `continuation-maps--breaking-recovered-index-one` Formalized. Any acceptance of the full action requires separate review of that complete native attachment and the actual upstream family interface. The detailed geometric constructions in `NativeTube`, the coefficient/background modules, coordinate-jet modules and `NativeSection` require the separate native-construction review. This snapshot reviews their analytic consumers and the exact identities those consumers use, rather than duplicating that geometric review.

## Validation distinction

Compiler diagnostics use Lean 4.36 with warnings as errors and exact source/import hashes checked before and after each run. Cached prerequisites are qualified dependency evidence, not freshly rebuilt proofs. The original common fresh-root checker, exhaustive declaration/axiom audits, and independent complete-contract review remain separate evidence gates. Exact receipts and their source bindings decide which revisions were checked.
