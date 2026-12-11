# Independent compact occupied-plane adapter review

**Result:** source and mathematical contract review PASS for `OriginalCompactPlaneOccupiedUniform.lean`, blob `4e3688f348bf6ec3a59138197cd1d02b7b10c049` (three theorem heads). No source correction is requested. This is an uncompiled draft outside the active root26 and forest45 scopes.

## Exact primary sources read

- Generic original occupied-plane uniform estimate: `OriginalMovingPlaneOccupiedUniform`, `0ad1951e9285e1209fd9095ddd89306203bf81c7`.
- Actual plane-window record and its existing producer: `PhysicalForestCylindricalPackedPlaneOrdered`, `f7e52edca689288a8bedbdf25651cc40148a615b`.
- Compact local equation/density datum: `CompactBubbleExtractionCases`, `e7c04206262eba548bee41313c4685299418b49a`.
- Actual compact readout: `CompactBubbleOrderedGhostReadout`, `e52e42b2a0f538120589427ff2e4cc9d61b7872a`.
- Actual fenced readout/mass caller: `CompactBubbleOrderedGhostFencedReadout`, `31ec7692d0f990158b510c0b6e80a29f74258e30`.
- Actual maximality-to-clean-mass theorem: `CompactBubbleActualFencedCleanLens`, `89c07f2d4c62ad29524e505baeaafcbe96568fb2`.
- Compact product graph embedding: `CompactBubbleExtractionNormalization`, `fb0525f07e90c34c13b09c3fdd45c8115c3bc082`.
- Exposed physical strip definitions: `Floer/StripDomain`, `62cb92abf9466078052440dff701bfe872ce5452`.

## Window construction

The first theorem constructs the exact eight fields of NativePackedPlaneOpenWindows in their declared order. Its source neighborhood is the intersection of the actual complex ball with the inverse image of the real-product ball. Consequently the local continuation equation is used only where CompactBubbleLocalDatum supplies it, and the resulting real window satisfies the generic record's physical ball requirement. No equality between those two balls is used.

The Good predicate gives the actual local equation and density at every point of a nonempty window; early indices may have empty windows. Compact-centre convergence and vanishing outer radius eventually place the entire physical outer ball in the source neighborhood. The independently supplied genuine interior-clearance condition then places it in the open strip. The proof never assumes that the limiting coarse anchor itself is interior, so it remains applicable to a boundary coarse anchor with true interior physical balls.

The localStrip/smooth/confined/equation/density/outer fields all refer to the same literal selectedBubbleWindowMap, selector, shift and local datum. The definitions of openStrip and closedStrip are exposed public abbreviations; their membership coercions and the L coordinate projection agree with the construction. The imports expose the original compact map smoothness and the public generic window record.

## Same-readout upgrade

The second theorem uses the given NativeInteriorOrderedMarkReadout R without reconstructing it. Its constant is exactly R.mark i.val, and its exceptional set is exactly F i. The source clock and all widths are unchanged.

The original product inclusion is an isometry and a smooth graph embedding. Radial order proves each occupied middle width is strictly below the supplied outer width, which is the exact ratio required by the accepted generic estimate. Native clean mass and R.ghost then give TLU on the whole complement of F i. There is no selection, empty-exception assumption, image-smallness premise or assertion at an excluded point.

## Actual mass discharge

The third theorem derives its clean mass from the same actual P/Q/R, cardinal maximality and actual-map certificate. Its endpoint collars, native local datum, energy bound, old-core fences and ancestor rates are precisely the existing producer inputs.

The entire proof block from `intro i T hT hTF` through the native clean-mass application is identical to the corresponding existing fenced-readout proof after whitespace normalization (935 non-whitespace characters). It derives the signed inner-scale ratio from the literal first-width identity, and derives whole compact source containment from the existing outer-ball clearance and radial ratio. It does not add a clean-mass hypothesis.

## Scope and status

The retained geometric fence and radial hypotheses are existing actual producer outputs, not a claim that an arbitrary finite F is minimal. This adapter closes the pointwise-to-locally-uniform occupied-plane step when fed those outputs. Vacant intervals, excluded points, compact parent/root junction assembly and the complete compact class-conservation action remain separate.

All three heads have explicit Std3 print guards. Source review does not certify their elaboration or guard output; a fresh compiler/audit run is still required.
