# Independent review: literal growing-cut probe geometry

Status: mathematical and source-contract review passed; this isolated draft has not been compiled in the current 28-root acceptance run.

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalGrowingCutProbeGeometry.lean`, Git blob `2ed1abcf33bf999de5b101fab9ac5e2af4fcc3c5` (202 lines, three public heads). The preceding blob `4efa3c24a8ec2ffffa94e6313f0ee0fa33a04778` differs only in the private squeeze proof: eventual nonnegativity and the bound a/d ≤ 1/R now have explicit types. All three public statements and the actual wrapper are unchanged.

## Literal exterior and clamping

The pointwise lower and upper theorems use the full closed cut exterior, including its nonphysical seam, as defined in `NativeStripBoundaryDiscMainComponent.lean` (blob `5a431d4ad8128912347fa32b4a51020f13c2ae27`) and `NativeStripUpperDiscMainComponent.lean` (blob `76e7dbd61c8838b512d050c909c2f9220bc89419`). The left and right exterior pieces imply the corresponding horizontal radius bound through strict monotonicity of stripParameter. The lower top piece and upper bottom piece imply the vertical radius bound only after unclamping chordParameter. The explicit hypotheses aR ∈ [0,1] and Im z ∈ [0,1] justify precisely that step. The upper center is the literal s+i, and its bottom height is 1−aR. Thus the statements apply on seams and do not silently substitute a punctured or hole-trimmed bubble domain for the full exterior.

## Same original chart and endpoint ratios

The actual wrapper retains the supplied P, forest, actual-map certificate, parent row, strict clock τ and radii R. Actual parent anchors give |parent scale(τ n)|→0. Multiplying the stated relative cut-width limit by this limit and using eventual nonzero parent scales yields |child scale(τ n)|R(n)→0. Consequently the required unclamping bound holds eventually; it is derived, not assumed as an additional geometric input.

The stated relative-width hypothesis is exactly the output shape of `original_forest_exists_strict_cut_diagonal`, inspected at contribution `710923956d1daf71755b34d132931872e7fbaf4d` (source blob `e4133b662cfabf8a168e236d95b39e6bdef6870e`). That producer retains arbitrary chosen certificates on its same strict diagonal.

The actual child literal-edge certificate identifies its center with either its real part or its real part plus i. The pointwise exterior bounds then give child absolute scale times R ≤ probe distance. Since R→∞ and the scale is eventually positive in absolute value, the probe distance is positive and child absolute scale divided by distance tends to zero by the explicit squeeze against 1/R.

Finally, both the probe and child center converge to the same actual parent mark in the original signed parent coordinates. Their difference divided by the signed parent scale tends to zero. Taking norms gives the distance/absolute-parent-scale limit. The proof does not replace signed scales or assume that a subsequence-only limit holds on the original clock.

## Scope

No mass, image-control, Floer equation for a patched map, or re-applied maximality assumption occurs. The conclusion supplies radial endpoint inequalities for probes outside actual full growing cuts. It does not assert parent-junction image convergence, class additivity, finite simultaneous surgery or full level-class conservation. The isolated draft remains outside the current 28-root/55-head compilation inventory.
