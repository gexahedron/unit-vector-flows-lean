# Independent review of the growing ordinary-overlap estimate

**Result: PASS for the source mathematics and inspected Lean APIs. UNCOMPILED: this review is not kernel acceptance or an executed audit.**

## Immutable scope

I read all 304 lines of `JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap` at research commit `4f514ba6c935e0f0ae42f38c2783acd69953367b` (tree `e2d58a35fe8e75ff454d4600f62bc3f28dd39db6`, parent `8d7032bccce47558ddc5b85416777ad322d7ed07`). The exact UTF-8 source is 15,448 bytes, SHA256 `6cef30a2245eb6ef7075e51f5015156406fade969f8efd3cfe1140c963a3458e`, Git blob `9f33538ea6a5f6667589eb2d8beb54f2f370cdea`. Its explicit declaration inventory is two public theorems and three private helper theorems, with no new definitions.

[Reviewed source](https://github.com/gexahedron/unit-vector-flows-lean/blob/4f514ba6c935e0f0ae42f38c2783acd69953367b/docs/research/continuation-readout-retention-6e96/growing-overlap-candidate/JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingOverlap.lean).

The parent ordinary-splice implementation remains an uncompiled contribution. This report checks a mathematical extension of those exact source contracts; it does not upgrade the parent or this extension to accepted formalization.

## Public contracts and witness preservation

The negative theorem retains the original chord coordinates C, continuation strip w, ordinary strip u, actual preglue validity witness, endpoint-rate supplier at the original weight δ, exact negative collar, and smooth embedding. It proves the value plus full ambient Fréchet derivative bound on `|s + R/2| ≤ R/4`, comparing the actual preglue with u translated by exactly +R. The positive theorem has the corresponding actual −R translation and region `|s − R/2| ≤ R/4`.

Both conclusions choose a positive rate strictly greater than the same δ and a positive B before the eventual quantifier over R and the universal quantifier over every interior strip point in the growing overlap. They add no hypothesis bounding the desired difference, no replacement chart/frame/radius, no selected state, and no vanishing physical-residual hypothesis. The derivative is the full derivative in the two source variables, not only the longitudinal derivative.

## Proof checks

1. **One common rate.** The fixed-window theorem and matched endpoint jets may return different rates. The source takes their minimum. Both rates are positive and strictly above δ, so the minimum has these same properties. `endJetsAt_mono_rate` is applied in the decreasing-rate direction. Tail constants and thresholds are obtained after this choice, and `B = B₀ + Bw + Bu` is fixed before R.

2. **Fixed window.** The region `|s ± R/2| ≤ 1` uses the existing full first-jet estimate. The helper comparing the old half-neck exponential with the new quarter-neck exponential has exactly the needed inequalities: rate ≤ rate₀, rate₀ ≥ 0, R ≥ 0. The coefficient B dominates B₀.

3. **Strict complementary germs.** Outside the closed fixed window, `1 < |s ± R/2|` gives a strict ordinary-side or continuation-side inequality. These strict inequalities persist in a source neighbourhood. Intersecting that neighbourhood with the open strip makes the original `central` or `beyond` preglue identity available throughout the germ. The proof therefore derives the derivative identities from genuine neighbourhood equality; it does not differentiate a pointwise equality or an equality confined to one side of the splice boundary.

4. **Ordinary side.** The actual preglue equals the actual shifted ordinary component on the neighbourhood. Their ambient difference is identically zero there, so both its value and full derivative vanish. This is a statement about the difference on the pure ordinary side, not an assumption that the physical residual vanishes on the splice window.

5. **Continuation side.** The negative overlap lies in `−3R/4 ≤ s ≤ −R/4`. Thus s is on the continuation's negative tail and s+R is on the ordinary component's positive tail, with both absolute distances at least R/4. The positive overlap gives `R/4 ≤ s ≤ 3R/4`, with the opposite tail directions for s and s−R. The explicitly chosen eventual neck thresholds imply the correct tail thresholds in all four cases.

6. **Full chord cancellation.** The central comparison is the difference of two ambient errors relative to the same complete time-dependent Hamiltonian chord. A horizontal shift preserves the transverse coordinate. The chord terms therefore cancel as functions on the neighbourhood, including their transverse derivatives. The translation derivative identities are the actual `fderiv_comp_add_right` and `fderiv_comp_sub` statements. The subtraction helper retains both value and full derivative terms.

7. **Norm and exponential arithmetic.** The quarter-distance helper uses rate ≥ 0 and |s| ≥ R/4. The final triangle estimate is `(Bw + Bu) * exp(−rate*R/4)`, bounded by the chosen B. Boundary points of the fixed window enter the fixed-window branch; the germ branches are strictly outside it. The final conclusions intentionally quantify over `openStrip`.

The original preglue identities and endpoint-rate interface were checked against [ContinuationBreakingPreglue/Main](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationBreakingPreglue/Main.lean) and [ContinuationPreglueResidual/EndJets](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Unconditional/ContinuationPreglueResidual/EndJets.lean). The exact parent full-jet and fixed-window contracts are inherited from [the ordinary-splice contribution](https://github.com/gexahedron/unit-vector-flows-lean/tree/8d7032bccce47558ddc5b85416777ad322d7ed07/JainFirst/Unconditional/ContinuationPreglueResidual).

## API checks and their limit

At pinned Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `ContinuousAt.eventually_lt` takes the two continuous functions and the strict point inequality in the orientations used by the four germ constructions. `Filter.EventuallyEq.fderiv_eq` has the required neighbourhood-equality hypothesis and the named scalar parameter `𝕜`. The parent modules already use the same translation derivative APIs. The extension does not call a private helper from a parent module.

[OrderClosed API](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/OrderClosed.lean); [FDeriv/Congr API](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Congr.lean).

I found no concrete mathematical or inspected API blocker. Elaboration, all generated declarations, recursive axioms and executed contract printing remain to be checked by a future contribution build and audit. No compiler, cache mutation, controller change or production-source edit was performed for this review.

## The next boundary bridge

The proposed closed-strip value corollary is valid and minimal. Fix an admitted R and a longitudinal coordinate s satisfying the growing-window condition. Drop the nonnegative derivative term from the interior estimate. Continuity of the literal ambient difference in t extends the resulting scalar norm inequality from `Ioo 0 1` to its closure `Icc 0 1`. The window condition depends only on s, so the same rate, B and neck threshold survive unchanged. This supplies pointwise ambient smallness for the same original recovery Q at both boundary traces. It introduces neither a new chart choice nor a stronger decay assumption.

This value corollary alone does not provide the boundary-plane identities or smoothness of the recovered frame on a closed-strip patch. Those still need the original recovery/readout geometry. Full derivative estimates may remain on the open strip for the almost-everywhere operator estimate.

## Remaining integration requirements

The growing overlap resolves the width obstruction in the earlier fixed-window estimates: a transition supported on an interval of length proportional to R can have derivative of order 1/R. To use this in the completed splice construction, one must still retain the same recovery Q and original radius while obtaining smooth forward/reverse frame fields on the required closed-strip patches, both boundary-plane maps, pointwise inverses, and all four value/derivative constants before R. The actual complete coefficient defect must be controlled throughout the patch, retaining its nonzero reader-residual correction on the splice window.

The original weight must also be handled through the existing fixed-weight and directional-model interfaces. A bare translation of a two-sided weighted ordinary symbol crosses opposite signs of its logarithmic weight derivative on the growing overlap; it is not an exact weighted intertwiner. This unweighted ambient estimate, and the assertion rate > δ, do not by themselves establish a weighted operator defect or a right inverse. Finally, the retained three-piece patch interface has its own specified patch positions and model shifts, so applying it requires an explicit domain/cutoff/model identification. None of these remaining steps is claimed by the two reviewed theorems.
