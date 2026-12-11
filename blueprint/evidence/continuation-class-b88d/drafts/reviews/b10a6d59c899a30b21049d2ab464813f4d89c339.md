# Independent source review: actual compact extraction with nearest rows

## Decision and reviewed source

**Pass at the source-contract level.** Reviewed `CompactOriginalNearestExtraction.lean`, blob `d80bc96abd44338071081915151edf3963d85a68`, in full against its exact original assembly and compact mark producers. The new source has two public theorem heads and no new definitions:

- `JainFirst.Unconditional.ContinuationBubbles.exists_compact_original_all_site_extraction_with_nearest_rows`
- `JainFirst.Unconditional.ContinuationBubbles.compact_original_all_site_extraction_with_nearest_rows_for`

The construction produces nearest rows for the actual forest it assembles on the supplied original maximum. It does not assert nearest rows for an arbitrary already chosen weak forest. No correction is requested. This is a source-only review; compilation and a fresh complete-origin audit remain pending, and the source is outside compact7.

## Exact primary sources read

| Source | Git blob |
| --- | --- |
| Generic nearest-row forest retention | `ee9633b9e3aad724d722fcaeeefaaa37a8bcb8ea` |
| Compact original extraction structures and assembler | `c4576d7722bea16608b7243b91a9d577f17dbece` |
| Actual compact root mark equality | `dc0b1a3c9d7c9422f6bbd95ff3c3f00b68074f0b` |
| Actual compact nearest-edge mark equality | `58d9c3b6f85042d5aa46a7b241e44a0e8680c061` |
| Existing compact selected-window family extraction | `9be077b98974e0ca1c6350fb975d66b57747312f` |

In particular, the generic theorem `exists_matched_forest_with_nearest_rows_of_anchored_native_marks` takes the actual frozen packing and retention record, genuine anchors, ordered-level divergence, site injectivity, and root/nearest-edge mark equalities. It returns the forest, exact root map, full frozen-payload `HEq`, and `NativeForestNearestRows` together. The retained row is an output of the actual construction, not an extra input to the compact theorem.

## Supplied-maximum theorem

The first theorem retains the supplied `W` and literal `A : CompactActualForestPacking W`. Its only additional hypotheses are the same compact removal branes and original uniform energy bound used by the existing compact mark producers.

The ordered-center divergence is obtained by composing `W.ordered.divergence` with `A.strict`. Site injectivity is exactly `W.site_injective`. Filled values are the original `W.filled` values at the same site indices. Root and edge matching are discharged by the two established actual compact mark theorems. The edge producer does not need the separately supplied attachment-membership argument, so dropping that argument in the lambda adds no assumption and does not change its conclusion.

The seed-root surjectivity is read from the same `A.seedRoot` and `A.seedSites`. The original rescaled-tree constructor is called with the particular forest just produced, via `(F := Forest)`. Its equality `hT` then transfers all three facts to that exact returned tree: root identity, full payload `HEq`, and nearest rows.

The resulting `CompactOriginalAllSiteExtraction` has `chosen = A` by reflexivity. The `root_exact` and `payload_exact` fields are filled separately, and `original_indices` is the original `A.sequence_exact`. Consequently payload preservation is justified by the explicit `payload_exact` field, not inferred from root-label identity. The original maps, scale/center packing, selected windows and original clock are not replaced.

## Uniform family theorem

The second theorem starts from exactly `CompactSelectedBubbleWindowsFor F b L₀ L₁`. It unpacks the same compact brane certificates and the same three positive constants as the existing `compact_original_all_site_extraction_for` proof.

The quantifier order remains
`∃ δc > 0, ∃ δe > 0, ∃ χ > 0, ∀ original input/output/sequence/energy bound, ...`.
Thus the constants are chosen before the original sequence and its energy bound. It obtains one `W` from the selected-window input and one actual maximum `A` from the existing original compact packing producer, then invokes the new supplied-maximum theorem once. The same returned extraction carries nearest rows and all original extraction fields.

The input is a genuine existing compact selected-window property, not a matching record or a final class-conservation premise. Concrete paper comparisons can use the already established compact window constructors. The theorem itself makes no claim that every arbitrary compact family satisfies that window input without those producers.

## Scope and validation boundary

This closes the specific source-level nearest-row retention obligation for actual compact extraction. It supplies the forest prerequisite used by the original compact parent/root analytic adapters while preserving exact payload and original-sequence provenance. It does not itself prove class conservation or whole-domain convergence, and it does not close the action catalogue entry.

No production file, branch or manifest was changed during this review. Both new heads still require strict compiler acceptance and complete dependency-origin/type/axiom evidence.
