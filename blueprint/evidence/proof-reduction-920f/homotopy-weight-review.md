# Homotopy weight constancy from the original native coordinates

Review base: `0a6fe2edc75fc4c4c397a22d053b926a1aa0ea87`, 10 December 2026.

## Proposed retirement

Retire only `continuation-homotopies--parameter-weight-constancy`. Its original conclusion is local constancy, on the unbroken native parameterized moduli with fixed full endpoints, of the original integral labelled class evaluated by the fixed common character. This includes the relative topology at zero neck. It does not assert class addition at broken configurations, extraction, a compactification topology, or a collar.

Preserve the two original prerequisites `transverse-test-image--continuation-weight` and `continuation-homotopies--parameter-convergence-topology`. Add the already required `continuation-analysis--parameter-sections` and `capped-weights--continuation-moving-track-labels` as explicit prerequisite substitutions in every consumer of the retired action. The section and topology producers keep their original full contracts. Their local native zero correspondence and same literal physical readout are used, not strengthened.

## Exact original maps

At a center `(tau0,u)`, use the reference tube `S` retained by the original moving parameter section, on its original weight-delta completion. The section construction already specifies the nearby physical map as

    (relativeMovingTube W forward S tau0 tau).map b
      = sectionGaugePhysicalMap W forward tau0 tau (S.map b).

This is `relativeMovingTube_map` in `JainFirst/Pairwise/NativeRelativeContinuationSectionMovingTube.lean`. The state region, value reader, radius and source are literally unchanged by `relativeMovingTube_region`, `relativeMovingTube_value`, and the construction of `relativeMovingTube`. `NativeRelativeContinuationSectionMovingSelectedAttachment.RetainedMovingNativeSectionAt` uses this exact readout; it does not permit an independent replacement tube. The remaining parameter-sections action supplies the local native correspondence and native neighborhood in these coordinates, including the relative zero-neck chart.

The coefficient lower label is the already installed `movingCoefficientLower`, the inverse image of the original image-cylinder label under literal coordinate reassembly. Membership depends only on the sphere coordinates. `ContinuationMovingCoefficientLabels/Geometry.lean` proves `physicalProfile_subset_movingCoefficientLower` for every planar profile and identifies the original common labels with this lower support and the unchanged upper support. `ContinuationMovingCoefficientLabels/OriginalContract.lean` identifies the installed H class with the signed square of the same original physical map. The analytic moving boundary is never replaced by the larger coefficient support.

## Two explicit labelled homotopies

Fix a nearby pair `(tau,b)`. No path of native solutions is required.

1. **Radial reference-tube homotopy.** The path `r -> S.map (r * b)` connects `S.map 0 = u.map` with `S.map b`. The unchanged region is radial: `radial_mem_region`. The continuous full compactified-square homotopy is `exists_radial_native_homotopy` in `ContinuationNativeClassLocalConstancy/Radial.lean`. The original tube's side and full-end clauses retain the reference analytic track and upper support along the path. Read those tracks in the fixed coefficient labels. `signedSquareClass_eq_of_regional_native_readout` in `ContinuationNativeClassLocalConstancy/Class.lean` gives equality of the signed integral classes.

2. **Fixed-clock shear homotopy.** Keep both tau0 and tau fixed. Let

       kappa(q) = sectionGaugeClock forward tau0 tau q.

   At parameter r, apply `planarGaugeDiffeomorph W (r * kappa(q))` to `S.map b q`. `continuous_sectionGaugeClock` and smoothness of `planarGaugeMotion` give joint continuity in r and q. The clock is zero at the upper edge and both entire chord faces (`sectionGaugeClock_upper`, `sectionGaugeClock_chordStart`, `sectionGaugeClock_chordFinish`), so those maps are fixed throughout the homotopy. The planar gauge changes no sphere coordinate. Thus every point of the lower side remains in the same coefficient lower label; it need not lie on a particular member of the analytic moving-track family during this homotopy. At r=0 this is `S.map b`; at r=1 it is exactly the original nearby physical map by `relativeMovingTube_map_apply`.

Apply the accepted generic `signedSquareClass_eq_of_fixed_end_homotopy` in `JainFirst/Floer/SignedSquareHomotopy.lean` to the second homotopy. Combined with the first homotopy, the actual installed integral class of the nearby native solution equals the class of u. Evaluating the unchanged common character preserves equality.

The argument holds on the native neighborhood supplied by the existing local zero correspondence. Hence the class and its weight are locally constant. At tau0=0 the same argument restricts to the native half-neighborhood; it makes no use of negative necks or nonvanishing relative parameter directions.

## Why this removes an obligation

No additional analytic estimate, extraction, PDE passage, operator comparison, choice of regular datum, or new geometric witness is required. No joint compactified continuity in the varying neck is inferred from separate continuity: the second homotopy fixes tau and scales one already continuous compactified clock. Only the original parameter-sections native-coordinate neighborhood is used to cover nearby solutions. Neither homotopy is required to remain in the solution locus. Class addition at identity/composition/end-breaking faces remains the separate Open action `capped-weights--continuation-parameter-class-addition`.

This is an inlined consequence of accepted original-map class and gauge theorems plus still-required unchanged section/topology producers. It introduces no new Lean acceptance or status promotion. The expected unfinished reduction is one Open action and no new action.

## Independent source/contract review

The dependency-reduction reviewer independently checked the exact MovingTube map, region, full-chord and upper-edge theorems; the fixed-clock continuity and endpoint identities; the all-profile coefficient containment and original signed-square readback; and the radial labelled homotopy. Their verdict was that the reduction passes, provided the original parameter-sections and moving-track-label suppliers are preserved explicitly and the original physical gauge readback is used. Those requirements are included above.

## Separate index candidate rejected after further independent review

Keep `continuation-maps--breaking-recovered-index-one` Open. A proposed shortcut was to combine coherent class addition with the K chain-index identity to obtain `ind(g) - ind(w) - ind(v) = mu(0) = 0`, with the allowed component indices 0 and 1. A third independent review exposed a mismatch in the classes used by the two original contracts. Coherent class addition supplies `ContinuationStrip.polygonClass` in the enlarged coefficient lower label `C × P`; the moving-boundary chain-index formula consumes the collared/capped relative class for the genuine fixed Lagrangian lower graph `gamma_0 × P`. Local signed-class equality in the larger coefficient labels does not by itself give equality of the original collared classes. No accepted theorem identifying these exact classes, or proving injectivity of the induced label-enlargement map on the needed relative classes, was found. Such a comparison is plausible through the homotopy equivalence of the planar graph and plane, but it is additional adapter work and cannot be silently assumed. The newly inserted manuscript index paragraph has therefore been removed; no index obligation is retired.

Do not additionally retire either chain-index identity from the currently available relative-index sources. The accepted collared-Maslov APIs describe two strips with the same whole outer ends and explicitly do not assign an absolute Maslov number to an open strip. The current actual-index attachment work likewise contains a same-ordered-pair relative formula. A complete chain argument still needs shared endpoint determinant/angle/cap models across differently ended levels. The generic `closedLabelledThomWinding_signedSquare_sub_sum`, `squareVerticalChain_telescope`, and `sum_end_differences` finish once that shared geometry is available, but constructing that coherence cannot be silently placed into a narrower precursor.

## Manuscript changes and terminology

The v2 manuscript now gives the two-step proof of homotopy weight constancy. The proposed recovered-index paragraph was withdrawn after the class mismatch above was identified. The mathematical prose calls the relevant objects local solution charts; exact source/API terminology remains in this review rather than the paper. All existing labels, citations, displayed conventions and section structure are preserved.

A bounded terminology scan found no other unexplained native/packet/producer/readback/fullness/carrier vocabulary. The adjective 'retained' was removed from eight coordinate descriptions in the elementary trace geometry: the half-plane extension's base coordinates; the exterior product's base coordinates; the sign of q-star; the displayed q-star/t coordinates; boundedness of those coordinates; the gluing argument's base coordinates (now 'the same base coordinates'); the transverse coordinate t in first homology of the trace; and the incoming section's planar coordinate q0. These are the identical previously defined coordinates. The two substantive statements that the original homotopy interval and the selected almost-complex structure are retained remain unchanged. `git diff --check` passes.
