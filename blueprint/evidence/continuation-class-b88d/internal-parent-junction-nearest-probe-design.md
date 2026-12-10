# Internal parent-junction nearest-probe interface audit

Read-only scope: derive the geometric premises of `nearest_original_probe_excludes_intrusive_lens_point` from the exact retained nearest forest and the actual parent-disc lens geometry. No modified-map maximality, image-control conclusion, or class-conservation premise is used.

## Source bindings

- `OriginalNearestProbeGeometry.lean`, pre-compiler-repair blob `72894c2319df777d094a0cd42535c222411aeb10`; the public generic proposition is unchanged by the parent's current dependent-elimination repair.
- `OriginalForestNearestRetention.lean`, pre-quotation-repair blob `20bccdea9295d716087cb3d3c8294d80f5c8031b`; the relevant public path proposition is unchanged.
- `NativeForestNearestRows.lean`, `559c8167febbe7e7098a20576b9ba539b8c72e41`.
- `PhysicalForestConstruction.lean`, `0074f7de744f7ae2a582cbe1d27a0ee3d2f8a470`.
- `PhysicalScaleTree.lean`, `7b2a043c04b8b10c7d70c4e4580ced83cef57a31`.
- `PhysicalForestCylindricalPackedDiscData.lean`, `f2369a18aad038be37904268ae7ea99d282ce6d0`.
- `PhysicalForestCylindricalPackedDiscFences.lean`, `bd6d7e2a414c57091a2f8eedc31a6ea2afc1eeea`.
- `BoundaryNeckBypassCompactAncestorFences.lean`, `5f453971b3a81480d111e4fdd06ea2976ce32ce2`.
- `OriginalOccupiedExceptionSources.lean`, `874151f4cc44a71b2f41c8509501bc4f5d18ec55`.
- `PhysicalForestCylindricalPackedDiscChainMassInput.lean`, `cff0051ea563656333fc672aee816bda30227bee`.

## 1. Direct siblings cannot be native ancestors

Fix the actual forest `F` on `P`, its `NativeForestNearestRows F` certificate, and a recorded edge `F.parent inner = some(parent,q)`. Let the comparison family be direct children at this same mark:
`Cq = {j | F.parent j = some(parent,q)}`.
The argument also works for direct siblings at different marks of the same parent.

Suppose `inner` is a native affine child of such a sibling `j`. The sibling's recorded parent edge gives `j` strictly below `parent` in native scale, and hence `j ≠ parent`. The actual nearest row for `inner` then says `parent` is a native affine child of `j`. Composing the two scale inequalities contradicts `nativeScaleBelow_irrefl`. Thus the generic probe theorem's `hNoAncestor` is a consequence of actual nearest rows and scale acyclicity.

If the proposed ancestry is first supplied on a strict refinement, recover the original native relation with `nativeAffineParent_of_strict_refine`, using the actual packing's old pair classification, before applying the original forest's nearest rows. A general subsequential scale limit alone must not be promoted to an original-clock relation.

## 2. An intrusive lens chart lies at the same actual parent mark

Let `σ` be the exact strict clock used for a lens of positive width `d`. Assume the actual recorded inner-parent edge, together with:

- `d n / P.scale parent (σ n) → 0`;
- `(P.center k (σ n)-P.center inner (σ n))/(d n : ℂ) → z`, for a finite physical lens point `z`;
- `P.scale k (σ n)/d n → 0`.

The old parent edge already gives
`(P.center inner-P.center parent)/P.scale parent → q`.
The existing `original_relative_centre_via_smaller_chart` composes the finite lens displacement with the vanishing width/parent ratio, yielding
`(P.center k-P.center parent)/P.scale parent → q`
on exactly `σ`. Multiplying the two real scale ratios yields
`P.scale k/P.scale parent → 0`; eventual nonzero parent scale and positive `d` justify the cancellation.

This works for the stored signed parent scale, including upper-edge negative scales. No positive replacement of that scale is made. Strict vanishing of the lens/parent ratio is essential: a nonzero limiting ratio would generally move the parent coordinate away from `q`.

## 3. Coverage by an actual direct child follows on the original forest

The selected relation in step 2 is recovered on the original packing using `nativeAffineParent_of_strict_refine`. Its existential original attachment coordinate is identified with `q` by refining that original limit back to `σ` and using uniqueness of limits.

Then
`NativeForestNearestRows.exists_direct_child_path_at_represented_puncture`
returns a literal direct child `j` at `q` and an upward forest path from `k` to `j`. The existing `parent_path_native_relation` translates that path to `k = j` or native affine ancestry `k → j`. Refining this relation on the unchanged chosen clock gives exactly the generic theorem's `hCovered`.

Neither coverage nor sibling non-ancestry has to be added as an independent analytic premise.

## 4. The actual fence packet already supplies the required scale rates

For an actual `CylindricalPackedDiscOrderedFences C`:

- `C.inner_rate i` gives the inner-scale/lens-width limit at every occupied middle width.
- `C.ancestor_rate i parent` gives the lens width divided by the signed stored parent scale tending to zero. The actual recorded edge supplies its native-ancestor argument after refinement by `C.select`.
- `C.gaps` exports the analogous inner and ancestor rates for a strict intermediate probe width, on its exact `C.select ∘ τ ∘ κ` clock.

These are producer-derived fields, not missing all-scale hypotheses. Their proofs use the actual nearest parent's outer-width bound and the genuine ordered radial geometry.

## 5. Exact occupied-exception provenance is still erased by the current public C interface

The existing signed common-fence proof receives `point`, the full `IntermediateLensOldChart` classification, and exact finite-set membership from `intermediate_lens_common_old_trim_avoidance`. It then discards those witnesses and retains only a signed finite set and avoidance tests. The actual C constructor likewise returns only that weaker packet.

Consequently, an arbitrary supplied C does not justify an assertion that every member of `C.F` is an intrusive old point. This is the same harmless-extra-exception issue seen in other weak interfaces, not a counterexample to regularity.

A bounded retention producer can preserve the witnesses during the actual construction. If it reuses `exists_interior_common_finite_old_fences_with_sources`, whose finite set explicitly inserts zero, a convenient exact output is:

- `points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ`;
- full physical-chart classifications on the exact returned `C.select`;
- `z ∈ C.F i ↔ z = 0 ∨ ∃ j, points i j = some(compactBoundaryPhysicalOffset top z)`.

The offset is the identity at the lower edge and negation at the upper edge. Its involution and injectivity identify the signed finite set with the physical one correctly, and preserve nonzero points. The existing actual edge and old-center-in-strip argument places all signed intrusive points in the half-plane. One must not identify an upper signed point with its untransformed physical coordinate.

These witnesses can subsequently be refined along the already chosen readout clock without choosing a replacement readout. The paper-audit agent now owns this isolated actual retention producer; the claims-audit agent owns the complementary internal direct-child probe geometry.

## Result and scope

The internal sibling and intrusive-coverage premises have a concrete bounded proof path using already discharged original-chart geometry. The missing interface is exact producer retention of occupied exceptions, rather than a new energy or class hypothesis.

This audit does not claim whole-junction uniform image control, no-neck area on arbitrary growing regions, recursive surgery, or total class conservation. No paper correction is indicated by these source interfaces. Current compiler feedback and the unchanged 28-origin acceptance scope remain separate priorities.
