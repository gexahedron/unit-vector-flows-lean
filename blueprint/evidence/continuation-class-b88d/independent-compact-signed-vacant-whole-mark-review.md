# Independent review: compact signed vacant whole-mark control

## Source and status

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/CompactOriginalSignedVacantWholeMark.lean`, Git blob `b6a05ad623b556dff6c811ee5092c65aa447ee2d`, in full (347 lines).

**Result: pass at source-contract and mathematical level.** No correction is requested. This review is not a Lean build or fresh-origin acceptance result.

The source has two public theorem heads and one private helper:

- `compact_selected_vacant_half_annuli_whole_mark`;
- `CompactOriginalSignedRootCleanBands.vacant_half_annuli_whole_mark`;
- private `compact_signed_padded_mass_of_clean_rings`.

The namespace is `JainFirst.Unconditional.ContinuationBubbles`.

## Exact checked inputs

| Primary source | Git blob |
| --- | --- |
| CompactBoundaryPaddedChoice | 18ccb6faa933d92b29e7f06fdf882662c7477fea |
| OriginalNativeBoundaryNeckWholeMark | 8cbc968f07f53bb5a435de523a9105ee14ef1cfa |
| CompactBubbleAttachmentResidualBoundary | da0a1456a9b487d79f4125c1fbabdd80b148f195 |
| CompactBubbleAttachmentResidualPhysical | 673cc422afffc160df5353aa688660f628f8b8fd |
| CompactBubbleOriginalRootOccupiedSignedData | 1e16f07b5236b20de684255be3405e4c76a7c61e |
| BoundaryNeckBypassCompactOrderedZero | 00572796da09c24ef44ad2f0b4ff0d81d655fdf6 |
| CompactOriginalSignedOccupiedUniform | 6ebd5a233e43b7ae4ac58e0e02ae85753ec286bc |

The relative affine half-ball identity used for full padded-window containment was also checked against `40db8f26d4b474c4d2ac2cc730117103c1dc1327`. The compact smooth Euclidean graph embedding is the existing one from `CompactBubbleAttachmentResidualInterior`, `75a0c4eeae696ed9dda19a9522ef8373d6fff737`.

## 1. Clean rings imply small padded mass

The private helper invokes the exact compact padded-mass-or-strict-original-charge alternative. Its bad branch gives a positive lower bound for the original physical native mass on an actual intermediate probe. The supplied clean-ring hypothesis applies to the same strict clock and its exact positive intermediate radius.

The probe is contained in the fixed rescaled native boundary ring. Both are transported by the same original signed source affine map and horizontal shift. The ring is measurable by compactness and continuity. The native continuation density is nonnegative almost everywhere on its physical closed-strip footprint and integrable there. Thus monotonicity carries the charged-probe lower bound to the exact ring mass whose limit is zero. This is a contradiction on that same refined clock.

The helper therefore retains the genuine output:
for every positive threshold there are deep fixed-cut bounds, and for every fixed pair of admissible cuts the padded source area plus original physical native mass is eventually below the threshold. It does not interchange the fixed-cut and eventual-index quantifiers.

## 2. Whole-annulus image control uses localization

The public whole-mark theorem constructs the actual compact original windows from `exists_compact_comparable_boundary_native_windows`. Early windows may be empty; each fixed compact rescaled source test is eventually inside the genuine window. It uses the original local equation and density, identity graph gauge, actual compact fixed boundary brane, and compact Euclidean graph embedding.

The symplectic graph form, open tame neighborhood, product Lagrangian boundary and closed range are produced from the actual compact data. The proof then invokes `exists_original_native_signed_neck_whole_mark_control`. This theorem supplies the necessary boundary annulus localization and shell estimate; small mass alone is not used to infer an image diameter.

The outer ray supplies the graph anchor. Continuity of the actual graph embedding at `(p,x)`, convergence of the supplied outer parent ray, and its limit as the ray parameter tends to zero produce the anchor for each fixed sufficiently small outer cut. The actual source component tends to `p` simultaneously.

Full padded-window containment follows from the exact positive affine image of the compact relative half-ball `HP ∩ closedBall 0 (2*b)`. It includes the real boundary and the complete padded half-annulus. No interior-only test replaces that set. The inner/outer ratio gives the required eventual modulus inequality for the same fixed cuts.

The density comparison is only needed almost everywhere: the real axis has zero complex volume. The measure-preserving signed source map and horizontal translation transport the original density exactly to the physical footprint. Integrability, literal source area, and original mass are retained. The final application therefore controls the whole unpadded half-annulus in the prescribed neighborhood of the actual outer mark.

## 3. Same clean-band record and readout

The final theorem accepts the already constructed `CompactOriginalSignedRootCleanBands C` and an already supplied ordered readout `R` on `P.subsequence ∘ C.select ∘ τ`. It selects neither another record nor another readout.

The mark and its fixed label come from `R.outer k.succ` and `R.label k.succ`; positivity, decay and separation are the exact fields of `C`. The local equation is refined by `C.strict.comp hτ`. Every further bad intermediate refinement `ψ` is passed to `C.gaps` as `τ ∘ ψ`, retaining the original strips, source centre, widths and density. The final result stays on the supplied `τ` clock.

## Remaining scope

This is whole-value control on vacant signed bands between fixed deep cuts. The finite occupied exception sets, nearest-root geometry, whole root/parent assembly, and final class conservation are separate arguments. The source does not assert minimality of an arbitrary exceptional set, identify a stored puncture with a represented child, or assume an image-control conclusion as a hypothesis.
