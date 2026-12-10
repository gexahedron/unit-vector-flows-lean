# Whole-mark attachment for the recursive convergence route

Source audit by paper_audit, 2026-12-10, supplemented by a bounded direct-cutting review and the new moving vacant-band and occupied clean-lens source proofs. This note identifies a remaining bridge for the current recursive-convergence strategy and records an alternative strategy. It introduces no Lean assumptions or blueprint obligations and claims no completed whole-forest conservation theorem.

## Sufficient geometric input for the current route

Let i be an actual parent chart, q an actual parent attachment, and j range over the finitely many child branches attached there. After choosing expanding child cut radii R_j(n), the original-map statement used by our current recursive-convergence route has the following form:

For every target tolerance epsilon > 0, there is a parent radius rho > 0 such that, eventually, every native parent-coordinate point z with dist(z,q) < rho and lying outside every selected child core has original value within epsilon of P.map i q. The original source point is P.center i n + P.scale i n * z, and the original map is u(P.subsequence n).

The radius diagonal must retain the exact child cut certificates, tend to infinity in child units where requested, and make R_j(n)*|P.scale j n|/|P.scale i n| tend to zero. ActualForestSlowRadiusDiagonal supplies the numerical common selection once each fixed cut certificate is eventually available. It does not prove the uniform target-value conclusion above.

Once this original exterior conclusion and controlled child fillings are proved, OriginalWholeMarkConvergence can restore parent locally uniform convergence through the mark. The class induction can then excise the actual parent payload. This is a sufficient route to the next recursive step. Whole-mark uniform convergence is not logically necessary for exact class conservation: a direct relative-chain cutting argument could replace that step, as explained below.

## What is already available

- OriginalNativeSignedHalfDiscWholeMark.exists_original_native_signed_half_disc_whole_mark_control proves a genuine whole-half-disc image estimate for original maps. It requires the local continuation equation on the full relevant half-disc, a near anchor, and small total original density plus source area.
- BoundaryNeckAttachmentLocalization.exists_boundary_neck_chart_localization proves whole-half-annulus localization from small native area and one anchor. Its hypothesis does not assume the small image it concludes.
- BoundaryNeckResidualUniformAttachment.exists_native_boundary_attachment_or_uniform_charged_probe turns failure of the relevant small padded-neck mass into one uniform positive original probe, after removing the vanishing source-area term.
- CylindricalBubbleResidualActualMixedOuterCleanMass.cylindrical_actual_mixed_outer_clean_fixed_mass_zero and the corresponding interior machinery exclude fixed clean intermediate tests using actual-map maximality, retaining the original sequence and analytic payloads.
- BoundaryNeckBypassConstant and the ordered radial chain machinery prove common limiting values and matching through occupied intermediate scales.
- OriginalWholeMarkConvergence.original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform is the exact topological consumer for neighborhood image control. It does not prove that control.

## New source result: moving vacant-band padded mass

`OriginalMovingVacantPaddedMass.lean`, source blob `2d79cdadd9fefda8b777d82400d7baf62a1fd8ad`, has been written and independently reviewed mathematically. Compiler acceptance is pending and must be established by the separate executable evidence.

The public theorem `cylindrical_selected_vacant_padded_half_annuli_small_mass` derives a whole padded-annulus estimate from the existing actual selected graph equation, compact confinement, literal inverse-gauge boundary trace, an actual outer ray, and the proved clean-ring exclusion for every strict intermediate scale. For every theta > 0, it obtains A0 > 0 and b0 > 0 such that, for every fixed A >= A0 and every fixed b in (0,b0), eventually the original footprint of

`E_n = boundaryNeckHalfAnnulus (c n) (epsilon n*A/2) (2*rho n*b)`

lies in the closed strip and its original native mass plus `volume.real E_n` is less than theta. The eventual threshold may depend on A and b. This is not a single time after which all possible cuts work simultaneously.

Failure of this estimate would give a fixed positive native charge at a strict intermediate scale on a strict original selection. The existing charge-subsequence theorem first removes the vanishing geometric source-area term. The supplied clean-ring conclusion then contradicts that charge on exactly the same original footprint.

The companion `cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass` invokes the existing ordered-readout producer once, retains that same readout R and strict selector tau, and obtains this bound for every vacant adjacent band on `sigma ∘ tau`. Its anchors and frozen labels come from `R.outer` and `R.label`; the original clean-ring tests are composed with tau. It introduces no total-residual-mass premise or image-smallness premise.

This discharges a concrete analytic step for vacant bands in both strategies below. Existing graph-area comparisons and annulus localization or shell oscillation can consume such bounds. The source theorem itself does not construct a neck homotopy, fill occupied punctures, or assert a residual PolygonClass is zero.

## New source result: occupied clean-lens uniform convergence

`OriginalMovingOccupiedUniform.lean`, source blob `14f53eb0878662667ed9d62cd36023be36fd5f69`, has also been written and independently reviewed mathematically; compiler acceptance remains pending.

`cylindrical_selected_occupied_boundary_lens_locally_uniform` upgrades the existing pointwise ghost values and vanishing original native mass on every complete compact test in `HP \ Z` to locally uniform convergence there. Real-edge points are included. The proof uses the already proved exact affine relative-half-ball identities, the source-area formula `d(n)^2 * volume(T)`, the actual inverse-gauge anchor and the original signed half-disc image estimate. It assumes neither a small image conclusion nor an equation for a patched map.

`cylindrical_selected_ordered_ghosts_locally_uniform` consumes the very same ordered readout R and strengthens `R.ghost` at each middle occupied width. No new ghost or subsequence is chosen. It can therefore be applied to the R and selector returned by the vacant-band theorem, after composing the existing compact-test mass limits with that selector.

The finite set Z is still excluded. Locally uniform convergence on its complement does not control points approaching Z at changing scales or identify which child core contains them. This is the remaining coverage issue, rather than a missing local clean-lens estimate.

## Why the present statements do not yet complete this route

A parent half-disc can contain positive-energy child cores. Its total original density is therefore not small, even after all genuine children have been identified. Subtracting their area numerically does not establish a small-area hypothesis for the unchanged original map on the whole half-disc.

The surgically patched map has only continuity and exact boundary constraints. It need not satisfy the continuation equation, so the original-map half-disc estimate cannot be reapplied to it.

Earlier clean mass and radial-chain statements concern fixed compact tests, selected rays, or equality of endpoint marks. The new source results strengthen these to whole padded native-mass control on each vacant adjacent band and locally uniform values on each occupied clean lens away from its finite old sites. These results still do not provide a single uniform cover of every point in a shrinking parent neighborhood outside the removed cores. Off-puncture local uniform convergence and equality of marked limiting values alone do not imply this conclusion: continuous shrinking spikes give a topological obstruction to such an inference.

## Geometric bridge for the recursive-convergence route

To obtain the whole-mark input by this route, a same-sequence finite source classification would place every candidate offending point in one of:

1. A fixed regular region of an already represented component, where the original readback controls it.
2. A clean intermediate annulus between actual represented scales, where localization plus the actual maximality/probe argument controls it.
3. An expanding child core or its controlled boundary transition, where the chosen replacement is near the actual matched parent mark.

The construction must retain signed upper/lower source geometry, the actual inverse-gauge trace, all possible occupied intermediate scales, and the exact chosen cut radii. The new source proofs supply the quantitative clean-gap step and occupied clean-lens convergence. Coverage of the excluded points, the child transitions, and the finite junction classification still need to be attached. No current theorem directly supplies the complete uniform finite cover and its induction. Writing a wrapper which assumes the neighborhood MapsTo conclusion would not remove this gap.

Boundary cut supports are rectangular. A rectangle of horizontal half-width R and height R is contained in the physical ball of radius sqrt(2)*R*|scale|. The circular exclusion used in the approximate parent-readback consumer should therefore use 2*R or sqrt(2)*R, not R, when derived from the rectangle-exterior estimate. The slow-radius diagonal is unchanged by this fixed enlargement.

## Alternative: capped components and residual neck classes

Direct cutting can avoid restoring convergence of the patched parent through its punctures. Choose fixed disjoint seams around the finitely many punctures and an outer cut. Existing locally uniform convergence controls these compact regular subsets. Continuity of the filled parent at each mark then puts sufficiently small seams in contractible target neighbourhoods. Original-map convergence allows compatible small caps, preserving the actual boundary support where necessary. Compact-reference homotopy can identify the class of each capped component with its actual completed component or frozen payload.

Exact chain additivity would express the original labelled class as the sum of those capped component classes plus classes of the remaining neck and junction regions. Each artificial cap must appear with precisely the opposite orientation in the neighbouring piece. Fixed-seam closeness alone does not make the residual classes zero: a continuous map with constant seam values can still carry a sphere class in its interior.

A weaker possible geometric input is uniform small oscillation of every transverse neck circle or half-circle. Compact-reference retractions can then contract the angular direction to a radial reference path. That path need not remain close to one fixed mark. An interior residual sphere factors through a path; a boundary residual disc contracts into its actual boundary support. For the boundary argument, the two sides of the local half-annulus must carry the SAME actual boundary label. Two separately decorated copies of an equal support do not automatically cancel their labelled chains. The induced seam caps must also be compared with the caps chosen for the component pieces.

The existing interior and boundary shell-gradient/oscillation estimates are relevant to this weaker input. The new moving vacant-band source theorem makes the strict-intermediate-scale contradiction quantitative: it supplies whole padded native-mass bounds, on the same readout and selector, suitable for those estimates. A full contraction with compatible caps has not yet been constructed from them. Excluded sites at occupied intermediate scales, multiple children, signed boundary geometry, and junction regions still require actual same-sequence source classification and compatible finite cutting.

No complete integral-invariant injectivity theorem for the actual labelled pair was identified in this bounded review. Area, Maslov index, and the selected weight character cannot be substituted for exact PolygonClass equality. The inspected Kronecker injectivity statements identify cohomology classes from agreement on all homology classes; they do not prove that the selected character detects every labelled homology class. Vanishing ambient first homology likewise does not remove degree-two neck classes.

This alternative has not been implemented or accepted as a proof. It records that the remaining class-conservation argument may be pursued through coherent neck contractions instead of whole-mark convergence; neither route is asserted to follow from fixed seams and bookkeeping alone.

## Consequence for action status

The current contribution advances compact confinement, coefficient-label geometry, exact unpunctured leaf classes, approximate parent readback and strict quantitative selection. It now also contains mathematically reviewed moving vacant-band padded-mass and occupied clean-lens uniform-convergence proofs, whose compiler acceptance remains pending. It does not complete the recursive whole-mark route or the alternative direct-cutting route, nor the finite forest class assembly and actual moving frozen-label/collar transport. The full continuation class-conservation action remains Open. This clarification changes no source assumptions or blueprint obligations.
