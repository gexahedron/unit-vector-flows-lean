# Independent source review: actual preglue residual-reader coefficient

**PASS for the complete inspected mathematical source and production API usage. UNCOMPILED: no Lean execution or kernel acceptance is claimed.**

## Frozen source and scope

- Commit: `23a913d11b09dcdcecdef853874686050e972200`.
- Logical module: `JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound`.
- Research path: `docs/research/continuation-readout-retention-6e96/residual-reader-candidate/JainFirst/Pairwise/NativeContinuationPreglueReadoutResidualBound.lean`.
- Source SHA256: `4a46b6be7ea604b8e3f7c28526f36f39b95705f79a92ca9b2992acf3c3c684ad`.
- Git blob: `4154d4aa3779d8e2926f85781a869090388c29af`.
- Size and explicit inventory: 19,909 UTF-8 bytes, 368 lines, six public theorems and two public definitions. Generated/private declaration counts require an actual audit.

The reviewer read the entire source and its stated provenance, verified the exact public source bytes, inspected the actual production fields and helper theorem types used by all six proofs, and independently checked both copied end-jet proof blocks. The reviewer did not author or edit this frozen source.

## Exact coefficient and its place in the literal derivative

Fix the original coefficient datum A, one original framed section W, and a source point z. Write f for its actual retained feature, V(v) for the fibre derivative of A.readout at (f,v), ρ(v) for the existing smooth Gram left inverse of V(v), and Fz(v) for A.zeroth(W.background z,v). The second public definition is exactly

```text
E_W(z)e = (Dρ(0)[e]) (d(incl) at centre(z), applied to the actual K-residual of centre).
```

It is a continuous linear endomorphism of the original fibre. It is not defined to be the full desired splice defect, and no comparison estimate is placed in its definition.

The physical identity V(0) Fz(0) = d(incl)(actual residual) is proved through the original interfaces, in the correct order:

1. `W.zeroth_native` identifies the literal zeroth coefficient at zero with the same tube's native framed zeroth residual.
2. `continuationZerothResidualInFrame_eq_framed_origin` identifies that value with the same tube frame applied to the actual residual of `W.tube.map 0`.
3. `W.centre_map` replaces that represented map by the unchanged centre.
4. `readout_vertical_centre_frame` converts the original retained frame coordinate back to the ambient differential of the original inclusion.

Each equality uses the original datum K, original tube and same point z. The required open-strip hypothesis supplies the closed-strip premise of the last identity. No preglue zero equation is used.

The derivative identity is then genuinely about D(Fz), not an abstract replacement field. On the original ball of radius A.radius, the existing `A.readout_injective_ball` gives the exact left-inverse germ

```text
Fz(v) = ρ(v) (V(v) Fz(v)).
```

The source proves differentiability of Fz from `A.zeroth_smooth`, `A.backgroundSet_subset`, `W.background_mem`, openness of the original domain, and positivity of the original radius. It proves differentiability of V from the actual smooth readout. Differentiating the germ with the pinned continuous-linear-map application product rule yields

```text
D Fz(0)[e] = ρ(0) (D(V Fz)(0)[e]) + E_W(z)e.
```

The direction of `EventuallyEq.fderiv_eq`, the order of the two product-rule summands, the `flip` applications, and the substitution of V(0)Fz(0) by the actual ambient residual all match the declared conclusion. No derivative or residual vanishing is assumed.

## Compact bound before any neck or frame

The first theorem uses the compact set A.featureSet × {0}. At each point of that set, the original `A.readout_injective` field puts the actual vertical derivative inside the open injective locus. The Gram reader is smooth there, so its full derivative is continuous and bounded on that compact set. The proof restricts this full derivative along the actual fibre inclusion and bounds its operator norm in the original norms.

The bound Breader is chosen from A before any centre, framed section, neck R, or admissibility proof hR. The proof uses no assumed reader norm bound or coordinate derivative bound and no norm-one Euclidean identification. It bounds the derivative only at fibre zero over the fixed compact feature carrier. It does not silently assert a uniform derivative bound over the whole open fibre ball. Whole-ball injectivity is used separately and correctly for the derivative germ.

The uniform coefficient theorem then follows from the two actual operator norm inequalities

```text
‖Dρ(0)[e] r‖ ≤ ‖Dρ(0)[e]‖ ‖r‖ ≤ Breader ‖e‖ ‖r‖.
```

Its existential constant precedes every centre and every admissible framed section, and the estimate holds for every source point. This algebraic norm bound does not require the centre to solve a PDE. The literal derivative/physical identification is stated on the open strip, where its geometric premises hold.

## Original endpoints, neck quantifiers, and weight

The negative and positive theorems retain the same breaking family T, its one coefficient datum, original chord-flow chart, original ordinary/continuation pieces, full endpoint paths, tracks, branes, and weight δ. They accept only the already established `EndpointRateSupplier` at that original δ and the corresponding exact collar in addition to the original breaking family. Reader bounds, physical residual decay, the common rate, and a preglue zero equation are not new hypotheses.

The complete matched-end-jet and coordinate-end-jet proof blocks match production `negative_residual_of_original_weight` and `positive_residual_of_original_weight` byte-for-byte after only renaming the ambient embedding variable from i to incl. The exact matched supplier selects a common positive rate strictly above the unchanged δ. This rate is chosen before the neck.

| Side | Actual splice window | Positive tail used | Negative tail used |
|---|---|---|---|
| Negative | abs(s + R/2) ≤ 1 | Ordinary piece u | Continuation piece w |
| Positive | abs(s - R/2) ≤ 1 | Continuation piece w | Ordinary piece u |

The existing ambient residual estimate controls the actual physical preglue on that same moving window. The generic reader bound applies to `T.frames R hR`, whose centre is definitionally the same preglue. Off the window, the existing `T.preglue_at.at_length` and `off_splice` fields make the actual residual zero, so this concrete reader-residual coefficient is zero. The argument proves the estimate over the entire open strip without assuming that the whole preglue solves the equation.

The positive final constant `(Breader + 1) M₀` is independent of R and hR. The conclusion retains the full order: there exists a positive rate above δ, then a positive constant, then eventually every R, every proof that R is admissible, and every open-strip point.

The conclusion is the unweighted pointwise coefficient estimate `‖E_W(z)‖ ≤ B exp(-rate R/2)`. Accordingly the proof does not need a new sign assumption on δ. It does not claim the weighted section-norm exponent, change the centre of the original weight, or use a weighted translation isometry. The original weighted carriers remain in the types of the framed sections.

## Production interfaces checked

The reviewer inspected all used fields of `FixedCoefficients`, `FramedSectionAt`, `BreakingFrameFamily`, and both signed breaking-frame structures. In particular, feature compactness, original-ball injectivity, background membership/domain inclusion, native zeroth identification, actual centre equality, and the fixed-before-neck coefficient datum are existing production fields. They are not new reader-bound or splice-defect assumptions.

The six production inputs listed in the author's provenance were checked against their recorded Git blobs and SHA256 values. Additional frame/interface and Gram-reader sources were checked against immutable baseline `feb57f942cde3a9e2825a4074706e3d4eaa96a40`:

| Source | SHA256 |
|---|---|
| `NativeSelectedContinuationSectionCore.lean` | `d1b5a04b96e70f379bff887fad724c26b9f7367e4e867dc62f69ec5977e2ae20` |
| `ContinuationPreglueResidual/Main.lean` | `0dd114746ea21f9bf57e8de8d90a397a4bbbd79bdfcceb1bcceb4a2fe98e0374` |
| `ContinuationPreglueResidual/Norm.lean` | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` |
| `ContinuationPreglueResidual/Compact.lean` | `75230c719701152b30d86e8c45857ed3abb2efab15b2b03fba67a2afea222497` |
| `ContinuationPreglueResidual/EndJets.lean` | `c8a58ad18132973a2a678137fad0df31b5eec81e3cc32e399bcba6a150dc4bf3` |
| `ContinuationPreglueResidual/CoordinateJets.lean` | `9ef4dc957964e6c9efb5e7d45ad25d0ff3a711bd2b0457d8bc8009badb868d39` |
| `ContinuationBreakingFrames/Interfaces.lean` | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` |
| `CobordismFixedBoundaryAmbientLeftInverse.lean` | `92c7bd01571ce259641a077d8a807567717feed6800fdd707c6c726542e55f8b` |
| `CompactFiberDerivative.lean` | `09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b` |

The intended analytic dependency is the corrected `RegionalReadoutJets` implementation, SHA256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`, from commit `4dd8c3d1a9bb53528d3d1195623e15d55562dca2` and unchanged at `823065`. The direct `import all` is the correct access mechanism for its private `contDiff_readout_fiberDerivative` helper. The package's oldest research base does not itself replace that older analytic file; intended dependency identity must be retained at promotion.

The explicit finite-dimensional feature-space assumption is stronger than the abstract production interface's bare proper-jet-space assumption, and it supplies the required local ProperSpace instance. It holds for the actual compact and moving finite readout features under discussion. The result should not be described as a theorem for arbitrary infinite-dimensional feature interfaces.

## Nonblocking dependency improvement and boundary

The frozen source imports `NativeContinuationPreglueReadoutUniformJets` but does not use any theorem or definition introduced by that research module. The remaining public production imports and direct import-all of RegionalReadoutJets expose the inspected APIs. A separately recorded deletion of this one import can remove the uncompiled UniformJets/ten-core dependency chain without changing a statement or proof. This review remains bound to the original `23a913d1` bytes; any such revision needs its own exact delta record.

No concrete mathematical, field-name, argument-order, or import-access blocker was found. Actual elaboration remains untested for this new source.

The result controls and identifies one concrete term inside the actual zeroth-coefficient derivative. It does not identify or bound the whole splice coefficient difference, transfer the ordinary endpoint operator/index/kernel/phase data, construct the weighted cut-and-patch parametrix, or prove a sliced inverse. No paper correction is justified by the inspected statement alone; those remaining connections must retain the original physical data and weight.

No production source, pinned controller, cache, or compiler evidence was changed during this review.

