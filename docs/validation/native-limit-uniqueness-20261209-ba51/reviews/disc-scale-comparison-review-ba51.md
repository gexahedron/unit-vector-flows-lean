# Independent review: disc rescaling comparison

Reviewer: `claims_audit`, 9 December 2026. The reviewer did not author either reviewed core module. Both exact-source strict receipts were independently inspected; native attachment and full contribution acceptance remain separate.

## Exact reviewed core sources

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscCompactConvergence.lean` | `a77e31f953d727fbd671ea36100b86237e79d0624560c5a20903b548e8e84a10` |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscCompareCore.lean` | `1a0b4823ae0d4db8b7ba13ccc4d8bc3b515ffb8d9523cc70f074d3063bbc02f2` |

## Verdict

No mathematical gap was found. The comparison does not assume the two original disc scales have bounded ratio or already differ by an affine map. It derives a positive finite limiting scale ratio by compactness of a normalized two-coordinate sequence and rules out both degenerate endpoints by the supplied nonconstancy of the two limit maps.

The input that still matters is a centre bound in units of the sum of the two original scales. The native attachment does not postulate this bound: the separately constructed original-energy capture and exterior exhaustion force overlap of the two shrinking cores, which supplies the bound and identifies their boundary side. Thus the core's conditional statement is connected to the original native readings rather than being substituted for the missing analytic assertion.

## Moving points, including the boundary line

`locallyUniformOn_of_compact_closed` uses the compact neighbourhood `S ∩ closedBall z 1` in the relative topology of a closed subset `S` of the complex plane. The ball contains a neighbourhood of its centre, and the intersection remains compact because `S` is closed. Uniform convergence on every compact source set therefore gives local uniform convergence at every point of `S`, including its boundary.

`mixedValues_of_compact_closed` combines that local uniform convergence with continuity of the limiting map on `S`. It obtains convergence of `(n,z) ↦ f_n(z)` on the product filter `atTop × nhdsWithin S z`. Consequently the proof may substitute source points that vary with the sequence index and approach a finite boundary point. This is the needed justification when a scale ratio degenerates to zero; pointwise convergence at a fixed source point would not suffice.

## Literal rescaling identity and its sign

For the lower side the chart is `a + ε z`; for the upper side it is `a + i - ε z`. Both use positive `ε` and inward half-plane coordinates. `comparisonBoundaryAffine_change_scale` proves the exact identity with scale ratio `δ/ε` and signed node difference `(b-a)/ε` on the lower side or `-(b-a)/ε` on the upper side. The sign for the upper side follows from its reversal of both local real directions. Its positive scale still preserves the upper half-plane.

`disc_rescaled_limits_eq_of_ratios` evaluates the first rescaled reading at precisely this moving affine source point. Positivity of the original scales keeps every such point in the closed half-plane; nonnegativity of the limiting ratio keeps the limiting point there as well. The compact-convergence lemma gives the first limit, the second original reading gives the other limit along the same strict subsequence, and the literal rescaling identity makes the sampled values equal at every index. Uniqueness of limits in the metric target identifies the two original limiting maps on the full closed half-plane.

## Compact normalization and the two excluded endpoints

The proof sets

`α_n = δ_n / (ε_n + δ_n)`

and

`β_n = signed(b_n-a_n) / (ε_n + δ_n)`.

Positive scales put `α_n` in `[0,1]`. The supplied eventual centre estimate puts `β_n` in `[-C,C]`. Compactness of their product yields a single strictly increasing subsequence on which both coordinates converge. No individual choice of subsequence for the two coordinates is combined informally. The original source sequence, centres, scales and limit maps are retained; only their numerical ratios are read along this one common subsequence.

If the first limiting coordinate is zero, then the identities `δ/ε = α/(1-α)` and signed offset divided by `ε = β/(1-α)` show that the second disc is the first disc evaluated at one finite real boundary point, independent of its own source coordinate. The moving-point convergence result is valid at that boundary point. This makes the entire second limiting map constant, contradicting its explicit nonconstancy.

If the first limiting coordinate is one, the proof reverses the two readings. The identities `ε/δ = (1-α)/α` and reversed signed offset divided by `δ = -β/α` give the analogous constant first limiting map, contradicting its nonconstancy. The reverse sign was checked for both boundary orientations.

Therefore the limiting coordinate lies strictly between zero and one. The final ratio `r = α/(1-α)` is strictly positive and finite, and the final real offset is `d = β/(1-α)`. The preceding ratio-comparison theorem gives `v₂(z) = v₁(r z + d)` for every point of the closed half-plane. No extra scale-comparability premise has been introduced.

## Attachment to original native energy and faces

As context, the reviewer inspected `DiscCompare.discReadings_positive_affine`, `DiscOverlap`, and the final `DiscFaces` quotient step.

The two supplied native disc readings use the same original physical strip sequence. Their energy clauses identify the two specified total areas by uniqueness of the original real energy limit. Thus positivity of the first area also gives positivity of the second, and the actual area-density integral proves both limit maps nonconstant.

The first reading captures half of this positive original energy in a fixed multiple of its own shrinking core. The second reading makes the original energy of every set outside its own shrinking core smaller than that amount. Were the two balls disjoint, applying the exterior estimate to the first ball would contradict its captured mass. Their overlap bounds the actual centre distance by the sum of their radii. Distinct original strip boundaries are at least one unit apart, whereas both radii tend to zero; hence the sides agree. The longitudinal projection then supplies exactly the bound used by `DiscCompareCore`, with the original node and scale functions preserved.

The final positive affine coordinate change fixes the point at infinity. `DiscFaces` uses its accepted disc gauge on the Cayley compactification. At the one marked point omitted by the finite half-plane parametrization, the original normalized evaluation condition supplies equality. On the rest of the closed disc, the affine reading supplies equality. The original relative classes and marked-disc quotient points are then recovered from this actual reparametrization rather than assumed equal.

These contextual checks explain the role of the two core theorems; their native attachment modules still require their own exact compiler and exhaustive axiom/origin gates.

## Compiler evidence and limits

The current `DiscCompactConvergence` source has a strict exit-zero receipt with stable inputs and warnings as errors, elapsed 192.06 seconds. The current `DiscCompareCore` source has the corresponding strict stable exit-zero receipt, elapsed 145.42 seconds. Exact receipt hashes and source matches are recorded in the JSON record.

This review, together with the separate original-energy/area review, covers the substantive scale-comparison argument. It does not claim that all heavy native modules or all family consumers have already passed compilation, and it does not replace the complete recursive axiom/origin audit. No manuscript correction is indicated by the reviewed argument.

## Native quotient exposure refresh

The reviewer inspected the subsequent `DiscFaces` change adding only `import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass`. It exposes the existing evaluation-fibre representation needed by the proof; all statements and proof bodies remain unchanged. The contextual attachment hash has been refreshed in the JSON record to `d2c74c5839f15317a042b3952409e9bdc78c97613a3b76626f8e8b547170f70a`. The two strict-checked comparison-core source hashes are unchanged.
