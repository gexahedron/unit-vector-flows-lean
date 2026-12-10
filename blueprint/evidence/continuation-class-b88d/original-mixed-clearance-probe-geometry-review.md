# Independent review: nearest mixed-clearance probe geometry

Reviewer: claims_audit. Repository: gexahedron/unit-vector-flows-lean. Coordination action: #242.

Reviewed `JainFirst/Unconditional/ContinuationLevelClass/OriginalMixedClearanceProbeGeometry.lean`, Git blob `2ba803980534818e3b80eeb26947a312fd807ce9` (81 lines).

The sole public head is
`JainFirst.Unconditional.ContinuationBubbles.NativePackedMixedZeroSite.nearest_direct_child_probe_avoids_clearance_exceptions`.
There are no private helpers or public definitions.

## Exact producer interface

The input site Z, old-chart roles, exact physical exclusion membership and exact transformed signed-set membership match the output of the reviewed `OriginalMixedClearanceSources.lean`, final blob `9a34f17d4b943623883e6cab11b5537d0c92a199`. The theorem does not infer minimality of an arbitrary exclusion set. It explicitly requires the producer-retained provenance.

The original forest and packing remain fixed. The same recorded parent at the same native attachment mark is used. Nearest comparison covers every original direct child with that parent entry, including plane children. The additional strict selector merely refines the site's selected original clock.

## Geometry

Membership of the proposed signed limit is rewritten, using the exact signed-coordinate involution, to membership of the raw limit v in Z.physical_excluded. This correctly subtracts the drift ℓ before applying the signed offset and adds ℓ after applying its inverse. Both upper and lower signs agree with the original site's stored projected drift.

The raw v = 0 alternative contradicts the supplied nonzero raw limit. In the remaining alternative, exact provenance identifies a retained old chart with point v. Refining its role to the same Z.select ∘ τ clock forces the intrusive constructor and supplies both the center limit and small-scale limit.

The final call to `NativeForestNearestRows.nearest_direct_child_probe_excludes_intrusive_lens_point` is exactly the reviewed final bridge in `OriginalInternalNearestProbeGeometry.lean`, blob `7439c6164ace9a8db29a91f20b540a405664da90`. Its strict selector is Z.strict.comp hτ; its positive lens width is Z.clearance on that selector. The required inner/lens and lens/signed-parent ratios come from Z.sphere_lt_clearance and Z.clearance_lt_parent on the same clock. The retained roles supply every actual sibling role. No ancestry-coverage conclusion is assumed.

I also checked the actual definitions of NativePackedMixedZeroSite and IntermediateLensOldChart.refine in the existing repository. The stated fields and refinement directions agree.

## Assessment and limits

Independent mathematical/source-contract review passes. The nonzero premise is correctly on the raw child-relative limit v. The transformed signed limit is allowed to be zero, so this consumer repairs the artificial projection-exception obstruction without asserting that all signed points are automatically clean.

The theorem proves exclusion avoidance only. It adds no domain, uniform convergence, mass, analytic regularity or class-conservation conclusion, and invokes no maximality on modified maps. Original maps, signed parent scale, payload and clock are preserved.

This note does not assert Lean compilation, an executed exhaustive origin audit, production-inventory expansion or completion of the parent junction estimate.
