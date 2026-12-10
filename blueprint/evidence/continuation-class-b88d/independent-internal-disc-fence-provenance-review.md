# Independent source review: actual internal-disc fence provenance

Reviewed final source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalInternalDiscFenceSources.lean`, blob `66c49fb5ccffea67aae04b1c770564882877d803` (265 lines). This supersedes draft `65822939a6163f612442f2425c751e1f28f82a0e` only by three comment lines clarifying the signed coordinate involution. Every theorem type and proof is unchanged by that revision.

This is independent mathematical/source review. The source remains an isolated candidate outside the current 28-origin/55-head acceptance scope. Compilation and exhaustive-origin acceptance remain pending.

## Sources inspected

- Actual ordered-fence constructor and packet, `PhysicalForestCylindricalPackedDiscData.lean`, `f2369a18aad038be37904268ae7ea99d282ce6d0`.
- Existing signed ancestor-fence construction, `BoundaryNeckBypassCompactAncestorFences.lean`, `5f453971b3a81480d111e4fdd06ea2976ce32ce2`.
- Existing physical source-retaining finite-fence theorem, `OriginalOccupiedExceptionSources.lean`, `874151f4cc44a71b2f41c8509501bc4f5d18ec55`.
- Signed offset involution, finite-set double-map identity, and half-plane localization, `CompactBubbleOriginalRootOccupiedSignedFences.lean`, `38191c084e5fcbd6809b91d756c075ff7f1112c1`.

## Signed source-retaining helper

`exists_signed_boundary_common_native_clean_lenses_with_sources` invokes the already reviewed generic physical source-retaining producer once. It preserves that producer's exact strict selection, full `IntermediateLensOldChart` classification, and all old compact-test fences. It maps the finite exceptional sets by `compactBoundaryPhysicalOffsetEmbedding top`.

The exact membership equivalence is correct:
`z ∈ F_signed i ↔ z = 0 ∨ ∃ j, points i j = some(compactBoundaryPhysicalOffset top z)`.
Both directions use the actual involution. The explicitly inserted zero is handled separately and is not misidentified as a paid old bubble.

For a nonzero source entry, rewriting the option index to `some p` leaves precisely the intrusive old-chart constructor. The existing actual edge and old-center-in-strip theorem puts its signed transformed point into the half-plane. Zero is also in the half-plane. Mapping twice recovers the raw physical finite set, so the compact-test disjointness argument is exactly the original physical one.

The upper transformation is complex negation, a half-turn, not a reflection. The final comments now state the signed involution accurately; the proof and formula were already correct.

## Actual nearest-parent construction

`PhysicalAffinePacking.exists_cylindrical_packed_disc_ordered_native_fences_with_sources` has the exact same input binder block as the old actual constructor, verified mechanically. The complete old constructor proof was mechanically compared after three explicit edits:

1. replace the erased signed finite-fence producer by the source-retaining helper and retain `points,hRoles,hRead`;
2. spell out the same finite-index strict inequality using its natural-number values;
3. return those retained witnesses with the exact constructed `C`.

After those replacements the proof bodies are byte-identical. In particular, literal first/last widths, signed scale rates, all actual ancestor rates, source projection, compact-test fences, and universally refinable vacant-gap fences are preserved.

The output `points` and all their classifications refer to that returned `C.select`, that returned `C.width`, and the same original `P`. The output membership theorem refers to the same `C.F`. There is no later unrelated selection and no attempt to recover provenance for an arbitrary previously supplied weak C packet.

## Compatibility and scope

The raw physical classifications and signed membership formula match the complementary internal nearest-probe bridge. In particular, a nonzero signed exception supplies a genuine intrusive chart at the transformed physical point; the existing C ancestor-rate field then supports same-parent-coordinate coverage.

This closes an information-loss interface in the actual constructor. It does not assert whole-junction image convergence, vanishing mass on arbitrary growing regions, or class conservation. No new analytic, homological, no-neck, or modified-map hypothesis is added.

Both public theorem contracts pass independent static review. There are exactly two public theorem heads and no public definitions. Compiler validation and the unchanged exact-origin/closed-type/body/Std3 audit are separate requirements.
