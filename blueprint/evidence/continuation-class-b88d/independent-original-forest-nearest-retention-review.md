# Independent source review: retained nearest rows and actual upward paths

Reviewer: `/root/claims_audit`. Reviewed isolated candidate: `OriginalForestNearestRetention.lean`, Git blob `20bccdea9295d716087cb3d3c8294d80f5c8031b` (331 lines). Earlier candidates `5421808...` and `534c3bb...` are superseded.

This is a read-only mathematical and source-contract review. The candidate is not part of the current nineteen-source acceptance run. I made no branch, implementation, audit, or manifest changes and did not compile it.

## Verdict

The five proposed theorem contracts are mathematically sound on the inspected interfaces. The constructors retain the nearest-ancestor rows already proved inside the original construction, and the added path records actual successive parent steps. The anchored, original-rescaling, and cylindrical wrappers retain the same packing, payloads, original map data, and clock.

The candidate does not assume nearest rows for an arbitrary already-given weak forest. It returns them for the forest selected inside this strengthened construction and transports them to that exact forest's original-map and cylindrical outputs. This distinction is essential and is respected.

## Exact comparisons with the existing producers

| Candidate theorem | Existing source and blob | Checked change |
| --- | --- | --- |
| `exists_matched_native_forest_with_nearest_rows` | `PhysicalForestConstruction.lean`, `0074f7de744f7ae2a582cbe1d27a0ee3d2f8a470` | Preserves the constructor and returns its existing `hnone` / `hsome` rows |
| `NativeForestNearestRows.exists_direct_child_path_at_represented_puncture` | `NativeForestNearestRows.lean`, `559c8167febbe7e7098a20576b9ba539b8c72e41` | Retains the well-founded recursion's actual upward path |
| `exists_matched_forest_with_nearest_rows_of_anchored_native_marks` | `PhysicalForestAnchored.lean`, `78069ae59c43c7bcd39bb8cfaa18faaa702b3779` | Forwards the same anchored inputs and adds the rows |
| `exists_original_rescalings_with_nearest_rows_of_actual_neck_marks` | `PhysicalForestActualMarks.lean`, `b8f78c17ebacf1e00ecdaf4bf3b0e8856f119c71` | Keeps the same four-neck argument and transports rows via `T.forest = F` |
| `exists_cylindrical_bubble_all_site_extraction_with_nearest_rows` | `CylindricalBubbleAllSiteExtraction.lean`, `41299554bf71540c1bf67a180b3db462162f7da0` | Constructs the output from exactly the given chosen packing and returned tree |

I compared the declaration input substrings and the core producer bodies. The three forwarding theorems have textually identical input binders to their existing counterparts. The first constructor has the same input binders except that its root index is `ρ : Type` rather than the old constructor's universe-polymorphic `ρ : Type*`. This matches the existing `NativeForestNearestRows` interface and does not restrict the actual `ι : Type` cylindrical application. It is a small universe specialization, so the first theorem should not be described as a universe-polymorphic strengthening of every original constructor instance.

The first constructor body, from `classical` through the construction of `F` and before its final returned tuple, is byte-identical to the existing body. The four-neck case-splitting block is also byte-identical to the existing actual-mark producer.

## The retained rows belong to the exact constructed forest

The unchanged construction uses `native_parent_site_or_root P i` to choose `parent` together with:

- `hnone`: a node assigned `none` has no geometric native ancestor;
- `hsome`: every recorded parent is an immediate native ancestor, at the exact recorded attachment coordinate.

The proposed final tuple returns `NativeForestNearestRows F` as `⟨hnone, fun ... ↦ (hsome ...).1⟩`. Since `F.parent` is defined to be that very `parent`, the rows refer to the same witness. No second choice, alternate forest, or new geometric premise appears.

Its root equality and payload `HEq` remain the same `rfl` and `HEq.rfl` as before. Its original domain and curve equality fields are unchanged.

## Path direction and exact attachment coordinate

I independently inspected `MatchedPhysicalForest.lean`, blob `9a8b7a17e366134e20c08d76b31102fb5086eb8a`. Its definition is

```lean
def IsParent (j i : Fin N) : Prop := ∃ z, F.parent i = some (j,z)
```

Consequently `Function.swap F.IsParent` is the direction from a child to its parent. The candidate's conclusion

```lean
∃ j, F.parent j = some (p,q) ∧
  Relation.ReflTransGen (Function.swap F.IsParent) k j
```

therefore has the intended meaning: ascend from the represented chart `k` to the direct child `j` of `p`, stopping before the edge from `j` to `p`.

If `k` itself has parent `p`, uniqueness of the original affine-coordinate limit identifies its stored point with `q`; the path is reflexive. Otherwise its immediate parent `j` is still geometrically below `p`, by the nearest row. The existing private `original_relative_centre_via_smaller_chart` shows that passing through `j` preserves the limiting coordinate on `p`. Uniqueness identifies the intermediate coordinate with `q` on the same original clock. The recursive call applies to the actual recorded parent `j`, and

```lean
Relation.ReflTransGen.head ⟨z,hp⟩ hPath
```

prepends precisely the recorded step from `k` to `j`.

This is also the path construction used by the existing `reaches_original_root` theorem. The signed ratio argument uses eventual nonzero scales, not an unproved positivity assumption. The proof does not convert a subsequence limit into an original-clock limit: every limit in this induction already lives on the fixed packing clock.

## Anchored and original-map forwarding

The anchored wrapper retains exactly the old proof of attachment-domain membership from the native source fence, and the old proof of root-label equality from ordered shifts and root uniqueness. It changes only the called constructor and the strengthened return type.

The original-map wrapper first obtains one `F` together with `hNearest`. It then invokes the existing `exists_original_rescaled_matched_bubble_trees`, independently inspected in `PhysicalForestOriginalExtraction.lean`, blob `312f8dd524696c4f36179e587514716a569a0490`. That theorem constructs

```lean
⟨F, actual.maps, ...⟩
```

and returns `T.forest = F` plus `P.subsequence = P₀.subsequence ∘ R.select`. Rewriting by this same `hT` transports root equality, payload equality, and nearest rows to the same `T.forest`. The current proof does not combine unrelated existential witnesses.

The four source-geometry cases remain distinct: plane/plane, same-edge boundary/boundary, interior-in-disc, and boundary-clearance. Their marked-value equalities remain explicit hypotheses of this constructor. Retaining nearest rows does not claim to prove those analytic equalities.

## Actual cylindrical endpoint

The final wrapper calls `P.site_premises` for exactly the previously required seed surjectivity, shift order, and root uniqueness. It passes the same `P.payload`, `P.retains`, `P.actual`, actual filled-level function, and four-neck mark hypotheses to the strengthened producer.

The returned extraction is explicitly

```lean
⟨P, T, hT, hM, P.sequence_exact⟩
```

so `B.chosen = P` is reflexive, the original exact sequence identity is reused, and `NativeForestNearestRows B.trees.forest` is the certificate for that same `T`. There is no newly selected packing, root reindexing, or replacement payload.

## Import and linter assessment

The public nearest-row import is used by public statement types. The additional `import all` is used for the existing private `original_relative_centre_via_smaller_chart`; it should not be removed as an apparent duplicate. The all-site import supplies the actual cylindrical data and the original producer chain.

The geometry, actual-producer, and cylindrical variable blocks are separated by sections. This avoids leaking the first block's model-space instances into the final graph-theoretic `E` binder. The forwarding input blocks match the existing originals, and I found no added unused instance or missing combinatorial binder in their source contracts. This is not a linter result; the strict warnings gate must still check the elaborated declarations.

The candidate contains exactly five public theorem declarations and five corresponding axiom guards. The guards are intended checks, not evidence that they have run.

## Acceptance and mathematical scope

Independent source review passes, with the universe-specialization qualification recorded above. A fresh compilation, strict warnings gate, actual-origin exhaustive inventory, closed elaborated-type checks, and transitive standard-axiom audit are still required before acceptance.

This is a real retention improvement: downstream arguments can now use nearest geometry and actual ancestry paths supplied by the existing constructor. It does not show that every declared exceptional point carries a descendant, does not fill harmless exceptional points by itself, and does not establish the full finite-forest class-conservation identity.
