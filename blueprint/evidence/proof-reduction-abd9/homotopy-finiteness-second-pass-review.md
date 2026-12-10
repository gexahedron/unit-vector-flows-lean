# Second-pass review: finiteness of the full homotopy count

Reviewed on 10 December 2026 against
`ae82658f0ab95d0c5e68f2b638720e9759d4b026`, whose active graph has 137
Open actions. This report makes no graph or Lean-source changes. It adds no
retirement credit by itself, and claims no fresh Lean compilation.

## Decision

The separate action
`continuation-homotopies--homotopy-count-finiteness` can be eliminated by
applying the already accepted index-zero isolation theorem to the actual
state-plus-neck derivative, followed by the elementary finiteness consequence
of sequential compactness and isolation. Preserve both original prerequisites
at all three consumers:

- `continuation-homotopies--index-minus-one-single-level`;
- `continuation-homotopies--parameter-unbroken-convergence`.

Their unchanged dependency closure includes all required native chart,
same-operator Fredholm, regularity, index, energy and extraction inputs.
The retained Open producers are not proved or enlarged by this retirement.

## 1. The original carrier and chart requirement

For fixed original complete outer chords x and y, the counted carrier is
the entire set of pairs `(τ,u)` with `τ > 0`, u a native solution of the
same selected `H_(τ,c*)`, and its actual fixed-τ state index equal to -1
at the original weight. The same c* is fixed once. No energy cutoff,
translation quotient or replacement continuation family is introduced.

The original finiteness action already specifies isolation through the
native zero charts of `parameter-sections`. This is supported by the exact
unchanged upstream contracts:

1. `parameter-sections` requires the full residual to be jointly smooth in
   original state, geometric neck and relative parameter, and requires the
   local native zero correspondence with the actual moving tracks and
   original completion, including relative boundary charts.
2. `continuation-analysis--native-local-zeros`, its prerequisite, explicitly
   requires a homeomorphism to the original native zero set preserving the
   parameter and literal physical map, in the topology used for compactness.
   Its assumptions retain restriction of these charts to the H family when
   `parameter-sections` is constructed.
3. `parameter-chart-cover` explicitly requires a cover of the positive-neck
   native zeros by those joint native zero charts on open subsets of
   `X_j × Λ_c`, where X_j is the retained state space times the real geometric
   parameter line. Their correspondences preserve the literal map, τ and c.
4. `parameter-regularity` chooses c* in these same charts and asserts
   surjectivity of the original state-plus-neck derivative at every required
   zero.

A pointwise bijection of zero sets would not be enough. The retained native
zero-chart requirement includes the inverse-topology statement above; it
remains Open for the actual H family. This review does not infer that
statement from joint smoothness or from fixed-K charts alone.

At any counted point, τ is strictly positive. Restrict its existing joint
chart to positive necks and to the single fixed relative parameter c*.
Exact parameter readback restricts the homeomorphism to these fibres. Thus
the relevant local nonlinear map is a map on the original state times ℝ,
with c* fixed, and its zero set is homeomorphic to the original native pairs
near this same `(τ,u)`. No half-line inverse-function theorem is needed:
there are no counted points at τ=0.

## 2. The same state-plus-neck operator has index zero

The unchanged `parameter-fredholm` action expressly requires the fixed-state
block to be the full original continuation operator identified for H_τ,
including its moving boundary variation and original weight. Its dependency
on the state-Fredholm construction and its same-block attachment retain the
`hL` needed below. Fredholmness of an unrelated full operator would not
provide this hypothesis.

The accepted theorem
`NativeRelativeContinuationSection.moving_geometricDerivative_index`, in
`JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean`, concerns
the literal original relative section Ψ and its geometric neck derivative:

```lean
(fderiv ℝ (fun q : State × ℝ ↦ Ψ (q.1, (q.2, p₀.2)))
  ((0 : State), p₀.1)).index = L.index + 1
```

Its explicit `hL` asserts Fredholmness of the identical frozen-state
linearization L. `moving_stateDerivative_native` and the same-section
realization preserve the actual coefficient operator. The moving gauge,
map and frame remain inside the differentiated expression. For the compact
version, `compact_geometricDerivative_index` supplies the identical formula
for its original state block. These are accepted operator formulas, not
new assertions of the required geometric Maslov attachment.

At a counted point, the retained state index is -1. Set `p₀.2 = c*` and
use the original chart centred at that point. The full state-plus-neck
derivative D therefore has index `-1 + 1 = 0`. Its Fredholm witness gives
finite-dimensional kernel, and `parameter-regularity` gives surjectivity of
this very D. The independent original geometric/index attachment remains
in the prerequisite closure. No autonomous-translation dimension is
subtracted, and the relative perturbation parameter c is not counted as a
state direction.

## 3. Isolation and full sequential compactness

At the unchanged TauCeti pin
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`,
`TauCeti.not_accPt_levelSet_of_index_eq_zero` in
`Analysis/Fredholm/LevelSet/Basic.lean` takes `HasFDerivAt`, surjectivity,
finite-dimensional kernel and index zero. It concludes that the point is
not an accumulation point of the level set. The existing elementary
`isOpen_singleton_iff_punctured_nhds` and
`nhds_ne_subtype_eq_bot_iff` convert this to isolation in that level set.
The same primitive application is already compiled in
`NativeSelectedStageRegularIsolation.lean`; its autonomous slice is not
reused here.

Apply the generic theorem directly to the state-plus-neck map at fixed c*.
The retained homeomorphism transfers isolation to the original native pair,
and hence to its index-minus-one subfibre. This does not require an
index-locally-constant theorem: an isolated point remains isolated in a
subspace. Equality of pairs keeps both τ and the literal original map;
the remaining continuation-strip fields are proofs.

For an arbitrary sequence in this whole fibre, the already required
`parameter-fixed-index-energy` gives one energy bound at state index -1.
Pass to a subsequence whose necks converge in the extended nonnegative
interval. The unchanged `parameter-ordered-levels` supplies the same
retained extraction. The original `index-minus-one-single-level` conclusion
then says that its limit is exactly one original native solution of state
index -1 at `τ∞ ∈ (0,∞)`, without bubbles or additional levels. In
particular, neither zero neck nor escaping infinite neck is a possible
limit of the counted sequence.

The original `parameter-unbroken-convergence` supplies convergence of τ
and uniform convergence of the unshifted maps on the full compactified
square along that same subsequence. This is convergence in the original
native pair topology used by the retained joint zero charts. The limit
belongs to the same counted carrier. Thus every sequence has a convergent
subsequence in that carrier.

If the carrier were infinite, an injective sequence of its points would
have such a convergent subsequence. Isolation of its limit would make that
subsequence eventually constant, contradicting injectivity. The entire
counted carrier is therefore finite.

The argument does not use the index-zero H compactification, its convergence
topology or its finite added boundary. In particular, it does not reason
circularly from the finite H count needed by that later compactification.
No uniform-energy cutoff is used to define the counted set: its energy
bound is a consequence of the already retained fixed-index theorem.

## 4. Dependency and source checks

The current original prerequisite closure was checked to contain all eight
of these actions:

- `continuation-analysis--parameter-sections`;
- `continuation-analysis--native-local-zeros`;
- `continuation-analysis--parameter-chart-cover`;
- `continuation-analysis--parameter-fredholm`;
- `continuation-analysis--parameter-regularity`;
- `cylindrical-comparison--actual-index-attachment`;
- `continuation-homotopies--parameter-fixed-index-energy`;
- `continuation-homotopies--parameter-ordered-levels`.

The three original consumers are
`continuation-homotopies--parameter-convergence-topology`,
`continuation-homotopies--end-breaking-preglue-error`, and
`continuation-homotopies--end-breaking-uniform-inverse`. Replace the retired
action by both original prerequisites at each consumer, without changing
their statements, assumptions, witness selections or statuses.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean` | `e0a70767218dcf844f83b3ccb5a194511313cd0dca095a8f79c441e7fecf7c25` |
| `JainFirst/Pairwise/NativeRelativeContinuationSectionCompact.lean` | `26e903c981f60ff7d771be3c3db91e71b816763e196ceb6a54ada7ccb468a61f` |
| `JainFirst/Pairwise/NativeSelectedStageRegularIsolation.lean` | `2d83795e2909b35c27fa6582d0a00d05b7aab3ba13a866eb7214ca1ab62d94e8` |
| Pinned TauCeti `Analysis/Fredholm/LevelSet/Basic.lean` | `7f1cb73182b96228414ff34ba0462bab79d607adb9a8a870f187a6211d24a187` |

The first three hashes occur in the current accepted source audit. The
TauCeti source was checked against the exact Git blob at the unchanged pin.
The same-section index formulas and their precise `hL` requirements were
also independently reviewed in `independent-class-collar-review.md`; their
earlier retirement was already merged upstream and receives no new credit.

This is one additional candidate with zero new independent actions, subject
to actual graph migration. The `proof_elimination` reviewer independently
read the original contracts and accepted the same-data implication, expressly
retaining the Open H native-homeomorphism requirement upstream.

An in-memory-only replacement of this action by its original two prerequisites
at all three consumers gives 761 nodes, 615 Proved, 136 Open and 10
Conditional. No conditional-hypothesis pointer targets the removed action.
Every surviving prerequisite closure is exactly its original closure minus
that ID. Applying the five second-pass candidates together in memory gives
757 nodes, 615 Proved, 132 Open, 10 Conditional and 2019 arrows, again with
no missing dependencies, cycles or changed surviving prerequisite closures.
These projections do not change the active graph; its migration and final
independent audit determine the published count.
