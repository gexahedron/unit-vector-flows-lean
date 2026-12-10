# Independent full boundary cut support review

Reviewed source: 97da79475e182950b6129d18b75fa47928fcbc9e.
Proposed path: JainFirst/Unconditional/ContinuationLevelClass/NativeBoundaryCutSupport.lean.
Reviewer: claims_audit.
Status: source-level mathematical and exact support-interface review passes.

The source contains two public theorems, native_lower_cut_support_radius_le and native_upper_cut_support_radius_le, and one private elementary complex-distance lemma. Both public propositions retain a*R in [0,1] and the physical probe's imaginary coordinate in [0,1]. These are the correct hypotheses needed to undo the chord-coordinate clamp.

I checked the actual closed lower rectangle in NativeStripBoundaryDiscMainComponent.lean (5a431d4ad8128912347fa32b4a51020f13c2ae27), the upper cut/exterior orientation in NativeStripUpperDiscMainComponent.lean (76e7dbd61c8838b512d050c909c2f9220bc89419), and the explicitly qualified strict strip-parameter order equivalence in ContinuationBreakingPreglue/Coordinates.lean (770c135374c368da3e083e253de6cb78110927c3).

For the lower rectangle, its two compactified horizontal inequalities give s-aR <= Re(z) <= s+aR by strict monotonicity. The clamped height inequality becomes Im(z) <= aR using projIcc_of_mem for both inputs. Thus both coordinate differences from the literal center s are bounded by aR.

For the upper rectangle, 1-aR also belongs to [0,1]. Its reversed vertical inequality yields 1-aR <= Im(z), while physical strip membership gives Im(z) <= 1. Thus the imaginary difference from the literal center s+i is bounded by the same aR. The horizontal bound is unchanged. The proof does not confuse the upper signed normalization with a center on the lower edge.

The private lemma decomposes the exact complex difference into its real and imaginary parts and applies norm_add_le. It yields the conservative bound 2*aR from the two rectangular bounds; no stronger Euclidean-square-root estimate is claimed. Closed membership includes all seams, so this is a bound for the complete cut support.

No extra sign assumptions on a or R are hidden: the proposition explicitly controls their product. No target, image, mass, PDE or homology premise occurs. Together with an actual slow diagonal and the parent-relative scale limit, these bounds can discharge the physical support containment in ActualParentCutShrinking, but this source itself does not construct the cuts or the diagonal.

The two public guards and head inventory match. Strict compilation and exhaustive recursive origin/axiom verification remain pending for this isolated follow-on candidate. No source change or branch mutation was made.
