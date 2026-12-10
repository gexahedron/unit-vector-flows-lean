# Independent review: actual mixed-clearance exception sources

Reviewer: claims_audit. Repository: gexahedron/unit-vector-flows-lean. Coordination action: #242.

## Exact source

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/OriginalMixedClearanceSources.lean`, Git blob `9a34f17d4b943623883e6cab11b5537d0c92a199` (270 lines).

This final blob differs from `94497c9fa0a934fc314c074142d7c11d2e39ce1b` only by a direct import of `CompactBubbleOriginalRootOccupiedSignedFences`, supplying the signed-coordinate involution theorem. A mechanical comparison verified this exact single-import delta.

The public theorem is
`JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_zero_site_with_sources`.
The source also contains the private helper `exists_packed_mixed_projected_signed_fences_with_sources`. No public definition or other public theorem is introduced.

## Preservation of the actual producer

Compared with `PhysicalForestCylindricalPackedMixedZeroRays.lean`, blob `cc0ba4ef9cae20bae5eb9182bf64b79bda083f77`, the complete actual theorem input block is mechanically identical after renaming the theorem (1,107 characters). The proof before the replaced fence constructor is also byte-identical (2,229 characters). It retains the original packing, frozen payload, retention map, anchor ordering and uniqueness, actual plane child, signed boundary parent, immediate ancestry and real attachment-coordinate hypotheses.

The new fence constructor uses `OriginalOccupiedExceptionSources.lean`, blob `874151f4cc44a71b2f41c8509501bc4f5d18ec55`, to retain actual `IntermediateLensOldChart` roles and exact physical finite-set membership. The subsequent original orientation choice and nonzero-scale refinement remain in place. The final selector is the same composition τ ∘ κ ∘ ν used by the constructed site. The retained roles are refined by κ ∘ ν; both original and new footprint fences are transported by that same strict refinement.

The output constructs a site Z and retains its sources within the constructor. It does not assert provenance for an arbitrary externally supplied site.

## Signed geometry and finite sets

The old site field `Z.signed_excluded` is preserved, including its inserted zero. The additional signed set is the exact image of the physical finite set under the signed coordinate involution and the clearance drift, filtered to the half-plane. Its membership is proved as

w ∈ F iff w ∈ HP and signedOffset(top,w) + (if top then i else -i) ∈ Z.physical_excluded.

Both directions use the actual involution; the upper-edge operation is negation, not complex conjugation. The physical exclusions are exactly zero or an old chart's retained point. Consequently the new signed set does not automatically exclude the boundary projection. It also does not claim that projection is always clean: if the corresponding physical point is a genuine old point, the exact membership retains that obstruction.

The clean-footprint proof maps a compact signed test by the limiting translation, takes a compact thickening disjoint from the physical exceptions, and uses the existing `moving_root_projected_footprint_subset_thickening`. I checked that helper's actual source: its positive width, signed scale, drift tolerance and footprint inclusion agree exactly with this application. The original signed set contains the new one, so its original fences are recovered without altering any Z field.

## Assessment and limits

The strengthened contract is mathematically faithful to the actual mixed-clearance producer. It adds finite provenance and clean tests without adding analytic assumptions, assuming image control, changing original maps, or invoking maximality on a modified sequence. The exact shared clock and payload are preserved.

This is independent source review, not a Lean compiler result. No build, exhaustive actual-origin axiom audit, inventory expansion, branch mutation, or full class-conservation acceptance is asserted by this note. The candidate remains outside the current 28-origin production inventory until separately integrated and verified.
