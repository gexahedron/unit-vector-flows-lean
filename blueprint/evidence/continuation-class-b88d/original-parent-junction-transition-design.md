# Bounded design: the original parent-junction transition after child cuts

Source checkpoint reviewed: `ff9880ed2826d713264a20664ff1f4270f3b2bff`, together with the already reviewed local compiler repairs. This is a read-only design, not a proved full junction theorem. Current proof sources remain subject to the ongoing compiler cycle. No manuscript correction is inferred from an unfinished Lean adapter.

## Required estimate, stated on the original sequence

Fix the actual retained packing P, frozen payloads Q, retention R, actual-map certificate, maximality certificate and matched forest F with its actual nearest rows. Fix a parent i and one recorded attachment q. Write

- C = {j | F.parent j = some (i,q)};
- Φ_i(n,z) = P.center i n + (P.scale i n : ℂ) * z;
- U_i(n,z) = (u (P.subsequence n)).map (Complex.equivRealProdCLM (Φ_i(n,z))).

The remaining useful transition statement is

```text
∀ ε > 0, ∃ ρ > 0, ∃ A > 0, eventually in n,
  ∀ z ∈ P.domain i, dist(z,q) < ρ →
    (∀ j ∈ C, A * |P.scale j n| ≤ dist(Φ_i(n,z),P.center j n)) →
    dist(U_i(n,z),P.map i q) < ε.
```

A finite family of fixed child radii can replace the common A. This is a whole uncovered-junction estimate for the original maps, not an assertion that the full original mass near q vanishes. At a represented site, the removed child cores may retain positive bubble mass.

When C is empty, the current actual no-descendant small-mass and boundary/interior filling theorems already target the necessary whole-neighborhood conclusion. When C is nonempty, those theorems cannot be invoked by deleting the children from P: their maximality certificate belongs to the original full packing.

For the surgery consumer, choose one accuracy/radius index at a time and then use the existing strict diagonal. Every assertion is eventually true for the chosen fixed parameters; an index uniform over all cuts is not being inferred. Inside child replacement pieces, the actual F.parent_match identifies their attachment value with P.map i q. Outside those pieces the existing approximate-cut error tends to zero. This original transition estimate, plus those elementary bounds, would give the patched parent's whole-neighborhood values without applying a continuation equation to the patched map.

## The retained geometric information is already available in the current 28-root source set

`OriginalOccupiedExceptionSources.lean`, blob `874151f4cc44a71b2f41c8509501bc4f5d18ec55`, contains `exists_interior_common_finite_old_fences_with_sources`. It retains, on the same common strict refinement,

```text
points : I → J → Option ℂ
∀ i j, IntermediateLensOldChart ... (points i j)
∀ i z, z ∈ F i ↔ z = 0 ∨ ∃ j, points i j = some z.
```

Thus a nonzero exceptional point has an actual old intrusive chart source. It is not an arbitrary extra point of a finite exception set. Its intrusive constructor gives the exact normalized old-center limit and the old-scale/lens-width limit zero. The same file provides the corresponding actual-root ordered-band producer. The generic retained theorem applies to internal nodes once the actual ancestor-rate premise is derived.

`OriginalForestNearestRetention.lean`, blob `20bccdea9295d716087cb3d3c8294d80f5c8031b` (pending quotation-only compiler repair), already contains `exists_direct_child_path_at_represented_puncture`. Its path goes from the actual old chart k upward to a direct child j at the same original parent coordinate q, with zero steps permitted. This supplies more than existence of an unrelated direct child.

`OriginalNearestProbeGeometry.lean`, blob `72894c2319df777d094a0cd42535c222411aeb10`, supplies `nearest_original_probe_excludes_intrusive_lens_point`. Its generic represented family C need not be the root set. The root-specialized consumer is therefore not a reason to remove the actual parent or change P. For the parent transition the intended C is the set of actual direct children at (i,q).

The remaining internal specialization has concrete geometric tasks: prove that two direct siblings cannot be ancestors of one another; transport intrusive center/scale limits through d/parentScale→0 to recover k→parent at q; use the retained direct-child path; refine that original path to the common lens clock. These are native affine/finite-tree arguments, not new analytic assumptions. The independent claims audit is checking these exact directions.

## Same-edge parent discs already have non-root clean-mass producers

The following sources were fetched at the checkpoint above:

| Source / exact theorem | Blob | What it supplies |
| --- | --- | --- |
| `PhysicalForestCylindricalPackedDiscData.exists_cylindrical_packed_disc_ordered_native_fences` | `f2369a18aad038be37904268ae7ea99d282ce6d0` | Actual nearest inner/outer disc widths, first/last signed-scale identities, old-test fences, and universally refinable vacant-gap fences. |
| `PhysicalForestCylindricalPackedDiscChainMaximal.cylindrical_packed_disc_fixed_clean_mass_of_actual_max` | `9c02acc1f993f62419cebe6768d565f3dede37aa` | `NativePackedDiscFixedCleanMass` from the exact retained maximal packing and actual moving graph data. |
| `PhysicalForestCylindricalPackedDiscChainMassInput.CylindricalPackedDiscOrderedFences.clean_tests_and_rings` | `cff0051ea563656333fc672aee816bda30227bee` | Occupied fixed-test mass and every strict-refinement/every strict-intermediate-width zero-ring input on the same C.select clock. |
| `PhysicalForestCylindricalPackedDiscRays.native_cylindrical_packed_disc_same_edge_actual_rays` | `cfd54d2302db5130a696bdf8c5c18d81237edab8` | Actual frozen parent finite rays and child infinity rays, including the upper-boundary signed-coordinate identities. |
| `PhysicalForestCylindricalPackedDiscChainActual.native_cylindrical_packed_disc_attachment_of_clean_mass` | `6d285059ce8a29e894ce705c6e104aba1f2dfdf5` | Existing assembly of those widths/rays into endpoint mark equality. |
| `PhysicalForestCylindricalPackedDiscChainPaper.cylindrical_actual_packed_disc_nearest_attachment` | `90421d57acb1982527552bf8251ad2b20e28fbcd` | Actual P/Q/R/maximality wrapper deriving that clean-mass input internally. |

In particular the nearest-parent disc fence producer derives the required ancestor bounds through `cylindrical_packed_disc_outer_width_bound` and `signed_middle_width_ratio_of_outer_bound`. The finite parent scale is the outer width. The actual parent is retained throughout. A root-only hypothesis must not be manufactured for this case.

The current disc fence structure does not itself export the intrusive-source witnesses. A construction retaining those witnesses should use the existing generic source-retaining fence theorem during selection, then refine those exact witnesses along the selected readout clock. They cannot be recovered for an arbitrary externally supplied F merely from its avoidance property.

## How the present mass and occupied estimates fit a transition proof

If the displayed transition estimate fails, choose an original strict sequence of bad points approaching q, outside increasingly large cores of every actual direct child. By finiteness, pass to one nearest direct child. Its center-distance d satisfies childScale/d→0 and d/parentScale→0. The finite radial trichotomy compares d with the retained occupied widths.

At a comparable occupied width, pass to a nonzero normalized bad-point limit. The retained intrusive sources plus the generic nearest-probe exclusion prevent that limit from lying in the occupied exception set. `OriginalMovingOccupiedUniform.cylindrical_selected_ordered_ghosts_locally_uniform` then controls the actual values at these varying points, using the same readout's ghost mark. This requires identifying that ghost mark with the actual parent mark, not only knowing equality of the two chain endpoints.

At a strict vacant gap, `OriginalMovingVacantPaddedMass.cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass` supplies arbitrarily small original native mass plus source area on a padded half-annulus, for each fixed pair of cuts. It retains the same readout and every strict-refinement zero-ring quantifier.

The existing analytic tools then have the right concrete shapes:

- `BoundaryNeckAttachmentLocalization.exists_boundary_neck_chart_localization`, blob `03bf2a578f0ba56c62596f697816718af51d43bc`, gives full inner half-annulus chart confinement from a true outer anchor and small padded graph area.
- Its proof uses `BoundaryNeckAttachmentEstimate.exists_boundary_neck_power_estimate`, blob `16913737ee27552665b60a9b27637b30fa0bd875`, whose constants are uniform in the conformal length.
- The original gauged graph area comparison converts the current native mass plus source area to the graph area in that localization theorem. The true boundary label and the original graph equation must be preserved through this conversion.
- Choosing the compact adapted-chart neighborhood inside a requested target neighborhood makes this a quantitative image estimate. The original readout's outer ray supplies its anchor. No image-smallness premise is needed in the intended proof.

This is a concrete analytic assembly still to be written. The current padded-mass theorem alone is not a class-vanishing theorem or a whole-junction image theorem.

## Smallest useful immediate retention step

`PhysicalForestCylindricalPackedDiscChain.lean`, blob `d382335b6f90efce6502acf1b155b2e9cd589b22`, proves adjacent `hEdge` equalities and then `hMarks : ∀ i, R.mark i = R.mark 0` for one readout R, but its final existential exports only R and equality of the two endpoint marks.

A same-readout consumer should retain `∀ i, R.mark i = P.map outer q` for a supplied actual readout and actual fence clock, deriving its clean-gap input from the unchanged P/Q/R/maximality data. It should not rerun readout selection or merely assume its own all-mark conclusion. This is the bounded isolated draft authorized next; it does not assert the missing junction image control.

## Plane and mixed cases remain separate adapter work

The audited source contains actual plane and mixed nearest-parent branches:

- `PhysicalForestCylindricalPackedPlaneOrderedChain.lean`, `f7652c2684e50d2074f7802b3b8e5ef561b88c1f`;
- `PhysicalForestCylindricalPackedPlaneCleanMassInput.lean`, `1d204412c8929ce5ca0f244008194f8bcfd5afb5`;
- `PhysicalForestCylindricalPackedInteriorDiscRays.lean`, `aac691a3c22078643f28afdcf24506ee11f14443`;
- `PhysicalForestCylindricalPackedMixedZeroBands.lean`, `7c1a9d6eb501fc6195632857eb4c607c18595730`;
- `PhysicalForestCylindricalPackedMixedZeroEndpoints.lean`, `fad59cbe05f088a186ef611ae9c273ff38c30a3d`.

These distinguish a plane parent, an interior point of a disc parent, and a sphere approaching the boundary of a disc parent. The last case has a real source-clearance/projection transition and must not be treated as a literal boundary disc or assigned an invented boundary trace.

Existing interior gradient, graph-lift, Darboux-localization and clean-mass tools are promising for the plane analogues. This bounded audit has not assembled their full occupied/gap image consumers or the mixed transition. It does not certify that the full action is closed or that every analytic adapter is already present.

## Consequence for the paper and action status

The paper's matched bubble-tree class accounting expects these actual component/neck transitions. Nothing in this audit shows a mathematical contradiction with that expectation. The present formal gap is the original-map finite junction estimate and its integration with finite exact surgery and collars. Whole-neighborhood convergence is sufficient for this recursive route; a direct capped-component relative-homology proof remains another possible route if its residual neck classes and compatible caps are actually proved.

The level-class-conservation action remains Open. No area/Maslov-to-integral-class injectivity, full neck class zero, continuation equation on a complement, or maximality of a pruned packing has been assumed.
