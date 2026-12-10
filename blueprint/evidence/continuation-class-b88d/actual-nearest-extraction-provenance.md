# Actual extraction: nearest-parent retention and frozen payload correspondence

## Scope and source binding

This is a source-contract and producer-provenance audit, plus a record of the additive wrapper authored in our claimed continuation class-conservation lane. It is not an executable Lean acceptance receipt.

New source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalCylindricalNearestExtraction.lean`.
Exact Git blob: `be745ca22658debf5477ff90b04ea03df3da5789`.
The source has three public theorem heads, no public definitions, and one standard-axiom guard for every head.

The original producer modules were fetched from current main during this audit; no existing source or branch was modified.

| Primary module | Exact blob |
| --- | --- |
| ContinuationBubbles/MatchedPhysicalForest | 9a8b7a17e366134e20c08d76b31102fb5086eb8a |
| ContinuationBubbles/PhysicalForestConstruction | 0074f7de744f7ae2a582cbe1d27a0ee3d2f8a470 |
| ContinuationBubbles/PhysicalForestOriginalExtraction | 312f8dd524696c4f36179e587514716a569a0490 |
| ContinuationBubbles/PhysicalForestActualMarks | b8f78c17ebacf1e00ecdaf4bf3b0e8856f119c71 |
| ContinuationBubbles/CylindricalBubbleAllSiteExtraction | 41299554bf71540c1bf67a180b3db462162f7da0 |
| ContinuationBubbles/CylindricalBubbleAllSitePaper | 609c6fd62e2ca9f53840c54958a4341378d502b5 |
| ContinuationBubbles/CylindricalBubbleAllSiteSelectedPacket | 33eb6cd575993faf4d7e653722337673c595d7fc |
| ContinuationBubbles/CylindricalBubbleAllSiteOriginalMixed | 1230c164b871754f01fdbc0c2342f67f77ea524e |
| ContinuationBubbles/CylindricalBubbleAllSitePackedMarks | 9bca3034711a49fba153a5bb6b4c21872dbf2b24 |
| ContinuationBubbles/CylindricalBubbleAllSiteMixedMarks | 6b049e6e456f2742a78b5ea6048729307df9fa25 |
| ContinuationLevelClass/NativeForestNearestRows | 559c8167febbe7e7098a20576b9ba539b8c72e41 |
| ContinuationLevelClass/OriginalForestNearestRetention | ee9633b9e3aad724d722fcaeeefaaa37a8bcb8ea |
| ContinuationLevelClass/OriginalCompleteFilledLevelConvergence | 445c4175389702151abc638399411d20cc03fe6a |

## Exact interface gap

`CylindricalBubbleAllSiteExtraction` stores the chosen actual packing, original rescaled matched trees, equality of root-tag functions, heterogeneous equality of the full dependent frozen-payload families, and the original index equation.

It does not store `NativeForestNearestRows`.

Likewise, `OriginalRescaledMatchedBubbleTrees` contains the matched forest, native original-map readbacks, and a root representative at every original site. Its type does not assert that an existing parent is immediate or that a recorded root has no geometric ancestor.

The public fields of `MatchedNativeBubbleForest` retain the forward geometric and value consequences of a parent edge. They do not contain the converse no-ancestor assertion or the immediate-ancestor property required by `NativeForestNearestRows`. Consequently the nearest certificate cannot be inferred merely by projecting fields from an arbitrary supplied extraction X. This audit does not claim a universal theorem for arbitrary weak forest records.

## Existing producer that already contains the missing certificate

The accepted `OriginalForestNearestRetention` constructor:

`exists_cylindrical_bubble_all_site_extraction_with_nearest_rows`

takes the exact same given packing P and the five actual mark equalities as the older row-forgetting extractor. It returns one extraction X with `X.chosen = P` and `NativeForestNearestRows X.trees.forest`.

At the lower construction level, `exists_matched_native_forest_with_nearest_rows` returns the original hnone and hsome certificates used to choose the parent map. The anchored wrapper retains their meaning on the actual native scales. The original-rescaling wrapper obtains `T.forest = F` from `exists_original_rescaled_matched_bubble_trees` and transports the already proved nearest certificate along that exact equality. It does not rebuild a different forest after the mark construction.

The older paper theorem calls the row-forgetting extractor. The additive wrapper uses the certificate-retaining extractor at the same point in the construction, with exactly the existing inputs:
- `P.original_root_mark hB`;
- `P.packed_plane_mark hB`;
- `P.packed_same_edge_disc_mark hB`;
- `P.packed_interior_disc_mark hB`;
- `P.packed_outer_boundary_sphere_mark hB`.

Thus nearest rows are discharged at initial existential construction from the original PDE/maximal packing producers. They remain an explicit premise only when a theorem is deliberately stated for an arbitrary already supplied X.

## Full payload correspondence

`X.root_exact` states only:
`X.trees.forest.root = X.chosen.payload.root`.

It must not be described as equality of frozen bubble payloads.

The full correspondence is the separate existing field:
`X.payload_exact : HEq X.trees.forest.bubble (fun k => (X.chosen.payload.terminal k).payload)`.

The new given-packing theorem exposes this heterogeneous equality against the original P terminal family in its public conclusion. The proof uses `X.chosen = P` and the actual `X.payload_exact` field. No class, map, or PDE property is inferred from root-tag equality alone.

In the filled-level cap proof in source445c, `root_match` followed by `root_exact` is used only to identify the original filled root value and its level/site label. That use is appropriate. The whole frozen-family identity remains available separately for the class transport and literal extracted-node correspondence.

## Three new public heads

All are under `JainFirst.Unconditional.ContinuationBubbles`.

1. `CylindricalBubbleAllSitePacking.exists_actual_extraction_with_nearest_rows`.
   Given actual P and the existing energy bound, constructs X once, returns `X.chosen = P`, nearest rows, and explicit HEq to P's full terminal family.

2. `CylindricalBubbleAllSitePacking.exists_actual_complete_state_with_whole_filled_levels`.
   Calls the first theorem, then the exact source445c consumer on that same X and nearest certificate. It returns the constructed complete coefficient-cut state and locally uniform convergence on every entire original filled level. No nearest, mark, image-smallness, cutting callback, or conservation conclusion is supplied as an input.

3. `retained_cylindrical_original_all_site_extraction_with_nearest_rows`.
   Reuses `retained_cylindrical_all_site_maximum_packet` with the old paper-family quantifiers and the original condition `edge ∉ s`. It retains nearest rows and full payload correspondence in the initial extraction output.

The first and second heads retain the exact supplied P by equality. The family-level head chooses its packing through the same original maximum-packet producer, then constructs its forest once. No claim is made that this existential witness is definitionally the opaque witness of the older theorem.

## Acceptance boundary

The source is an additive proof wrapper in our lane. Independent review and standard strict compilation/exhaustive actual-origin audit are still required before accepting these new declarations. This audit does not close the full paper class-conservation action or assert final matched-level/collar identities; those are separate integration steps.
