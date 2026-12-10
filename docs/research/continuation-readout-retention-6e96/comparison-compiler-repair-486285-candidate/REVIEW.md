# Comparison compiler repair from the original 48628572761 failure

Status: source repair candidate, independently reviewable and not compiler accepted. No Lean or Lake process was launched for this repair.

The original run 48628572761, attempt 1, job 149445943857 compiled proof `f4f661f27bc9bddfb38da1f7203871e2a386b1d4` under orchestration `bf7a2798d9158acdd6f9531800b9530332eadafe`. Its exact incremental log is preserved here: 11,051 bytes, SHA256 `2b39b8545588d5cc5b57293c1b4db826379ec80392bc40fc9d5794699708e144`. The required build failed; there is no fresh audit acceptance.

## Exact scope

Only three implementation owners change. The other two comparison owners, the exhaustive audit, its parser, the contribution manifest, all compiler controls and every workflow remain unchanged. The three changed files contain 48 source-written public declaration headers: 2 GrowingOverlap theorems, 2 HalfStrip theorems, and 38 cutoff theorems plus 6 cutoff definitions. Every one of those headers is byte-identical. All imports, heartbeat settings, other options and scalar cutoff definitions are unchanged. The full diff and reversible substitution list are provided separately.

| Actual diagnostic | Proposed source repair | Mathematical effect |
| --- | --- | --- |
| GrowingOverlap private `growing_firstJet_sub_le` includes unused `[FiniteDimensional ℝ A]` | Scope `omit [FiniteDimensional ℝ A] in` to that private helper alone | Removes an unused private instance. The norm/first-derivative inequality and its proof are unchanged. |
| HalfStrip private `halfstrip_norm_bound_on_closedStrip` includes unused `[NormedSpace ℝ A]` and `[FiniteDimensional ℝ A]` | Scope one `omit` command to that private helper alone | The continuity/closure argument needs only the existing normed additive group. No public premise or boundary conclusion changes. |
| HalfStrip calls nonexistent `SmoothEmbedding.continuous` in both signs | Use the existing `i.contMDiff.continuous` at all four appearances | Same original smooth embedding and continuous composition. |
| Cutoff complement derivative compares a function subtraction with its pointwise lambda | Add the public `Pi.sub_def` rewrite alongside `zero_sub` | Only exposes the pointwise function; the original derivative and sign remain unchanged. |
| Two cutoff denominator conversions also leave an equality of unexpanded derivative functions | Explicitly change each goal to the literal defining cutoff lambda before the existing `convert` and `field_simp` | Scalar denominator normalization no longer acts on an unresolved function equality. The constants remain exactly 16 and 64 times the original production derivative bound divided by R. |
| `isClosed_tsupport.preimage` lacks the required function argument | Apply `(isClosed_tsupport f).preimage continuous_fst` | Same closed support preimage and closure proof. |

## Pinned API evidence

The repository manifest pins TauCeti `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Their native source bytes were compared with those exact Git revisions before inspection; hashes are retained in `PROVENANCE.json`.

`TauCeti.SmoothEmbedding.contMDiff` is a public theorem returning the original embedding's smoothness. Its `.continuous` implication is already used throughout production. `Pi.sub_def` is the additive theorem generated from the explicit pointwise division identity in Mathlib's `Algebra/Notation/Pi/Defs`. The accepted-base production file `JainFirst/Pairwise/TrineSpatialGluingSplicedProfiles.lean` at `823065e09d10b0251c770b0f399ce9424fd15f50` uses exactly `simpa only [Pi.sub_def, zero_sub]` for an analogous complement derivative. `isClosed_tsupport` is the additive theorem generated from `isClosed_mulTSupport (f)` and therefore takes the explicit function argument used here.

The two inserted `change` commands expose definitions declared in the same cutoff owner. They leave the existing scalar `field_simp` proof identical to the already elaborated third cutoff bound. Neither a larger heartbeat nor a different radius, guard, rate, weight or represented state is introduced.

## Contracts and limits

The private instance omissions are intentional changes to private helper types and are disclosed; they are not described as literal preservation of every private telescope. The exhaustive audit inventories those helpers by actual origin/name/kind and prints their full actual types, so its source inventory does not need alteration. Every public source header and all surrounding public parameter declarations remain unchanged. A new hosted run and independent review of its actual rendered contracts are still required before compiler acceptance.

The mathematical construction is the same: original preglue and component, original signed source shifts, one rate above the retained weight, uniform constants before the neck, full source first jets, original closed support margins, and the exact auxiliary partition. No component witness, recovery choice, tube radius, phase or boundary certificate is replaced. No desired inverse, coefficient estimate, residual-zero assumption or weighted translation isometry is added.
