# Independent non-author review: six compiler-repair source files

## Verdict

**Bounded source-level GO for `f37bc09ec48f6f8b545687b108be77903a987252`.** The actual six-file delta repairs the reported proof/type-inference failures and extends the same explicit-model annotation to six corresponding constructors in four blocked consumers. I found no visible weakening of the original physical-phase contract or added analytic premise.

This is not a compiler pass or equality comparison between old and new elaborated types. The earlier failed sources did not supply accepted elaborated declarations for that comparison. Fresh compilation, complete printed types/bodies, actual-origin census, and recursive axiom audits remain pending. The 258-head primary and 265-head integration acceptance boundaries are unchanged.

I authored none of these implementation files or repairs. I inspected the immutable Git objects, actual old/new source, the already existing ReferenceCovector construction, and the exact locked mathlib/TauCeti definitions. I ran no Lean compiler, build, runtime/cache mutation, or source edit. This additive report is separate from the repair candidate.

## Immutable composition and exact change boundary

[Combined candidate](https://github.com/gexahedron/unit-vector-flows-lean/commit/f37bc09ec48f6f8b545687b108be77903a987252):

- Commit: `f37bc09ec48f6f8b545687b108be77903a987252`.
- Tree: `df314643676ba5b96a6cf6a1c97cfa41a7f61f3c`.
- Ordered parents: `c8ca2835ff312207b3fa1c49fc71cdcda916689e`, `161e60cee3a4e3b9d13ac5e2be85f7c6941567f4`, `0ca191f30b5ebf304103b7ab3fd1b8f23565ee86`.

An independent traversal of the differing trees found exactly six modified regular files, preserving every path, mode, and all other content from the first parent. There are no additions or deletions. The two authorship parents do not introduce their historical trees into the candidate.

| Source | Reviewed resulting blob | Scope of change |
| --- | --- | --- |
| LinearSlice.lean | `fb7ce00a9866e6707f35fdae609e114c7e090f8f` | Two proof expressions |
| ReferenceComponentTest.lean | `d169343c960604bb210a44c99ad09bcb90b1a8a6` | Floer strip qualification, two model annotations, explicit subset-domain binder |
| CompactReference.lean | `81de74a218c50636823184e159f135f213645a3b` | Two `(E := Fibre)` annotations |
| MovingReference.lean | `5cd843aefcff2ec6428db6fba4ac2a576ae06ed4` | Two `(E := Fibre)` annotations |
| ReferencePhase.lean | `3d8d9a4718bbedfb115b98dba854fb247c9a068c` | One `(E := E)` annotation |
| PaperPhaseContract.lean | `8c9e9744541db6b7852aefee8445fbfc108b19b6` | One `(E := E)` annotation |

I recomputed the two reported repair SHA256 values:

- LinearSlice: `9ea25ff0d85676c5cf8eda0bdfd602903787bcca757f27d6dc938951e0f6260f`.
- ReferenceComponentTest: `31583aa18e7f990ec65b68964a13ab6c8a77516d4f95838825add7d15e3b69ea`.

All other 27 implementation modules, both existing audits, CONTRACT, manifests, workflows, gates, package/configuration files, adapter-independent source, and paper remain unchanged relative to c8ca. The candidate itself does not contain the separate focused diagnostic lane.

## LinearSlice: same scalar functional and source

The new LinearSlice source is exactly its c8ca source with these two replacements:

1. `compact := by simp` becomes `compact := HasCompactSupport.zero`.
2. `simpa [hzero] using hx` becomes `simp [hzero] at hx`.

All eight public theorem statement texts are unchanged.

The first replacement directly supplies compact support of the same zero cutoff in the auxiliary InteriorPhaseTest. In the locked mathlib source, the additive compact-support-zero theorem is generated from the protected compact-multiplicative-support-one theorem. Its assumptions are the existing topology and zero structure; it adds no compactness assumption on the strip or finite-dimensional assumption on the weighted source. The chosen auxiliary cutoff and covector remain zero. Source: [locked Support.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Support.lean).

The second replacement uses the already obtained preimage of scalar 1 and simplifies that hypothesis under the assumption that the same continuous linear functional is zero. It changes how the contradiction is discharged. The actual literal `StripW1p δ planes 4`, arbitrary supplied planes, normalization assumption, fixed fibre equivalence, scalar right inverse, and closed codimension-one kernel statements are preserved. It introduces no Floer-operator inverse or uniform-neck bound.

## Intrinsic covectors: preserve the supplied model

I inspected the actual dependency versions locked in lake-manifest.json:

- mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842), [IsManifold/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/IsManifold/Basic.lean).
- TauCeti `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, [Cotangent/Basic.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/VectorBundle/Cotangent/Basic.lean).

TangentSpace is a non-reducible synonym of the model E, with topological/vector-space instances. It does not derive a NormedAddCommGroup instance. TauCeti's cotangent total space has fibre `TangentSpace I x →L[ℝ] ℝ` and the already supplied model `E →L[ℝ] ℝ`. An unpinned implicit model argument can therefore be driven by the dependent constructor's expected tangent-space type before the intended E argument is fixed.

The repairs explicitly select the **existing supplied model** at the calls to referencePhaseCovector. They add no tangent norm instance, norm-choice function, cast operation, auxiliary covector, or new hypothesis. The pre-existing [ReferenceCovector source](https://github.com/gexahedron/unit-vector-flows-lean/blob/c8ca2835ff312207b3fa1c49fc71cdcda916689e/JainFirst/Unconditional/ContinuationPhysicalPhase/ReferenceCovector.lean), blob `ddd4adf9851b11c55855d3a43321529dee4aa8d2`, already constructs these same intrinsic cotangent sections directly from the continuous linear maps.

In ReferenceComponentTest, the componentPhaseWindow and referencePhaseCovector definitions are byte-identical to their prior definitions. The two plateau statements now name the intended Floer.closedStrip explicitly. The smoothness proof's subset binder names Point and Floer.openStrip explicitly. The two cotangent constructors pin E. These are exactly the stated edits, including formatting; I checked that reconstruction against the actual old source.

The normalized integral, nonnegative cutoff, compact support, true longitudinal derivative, physical base point, supplied S.frame, full open-strip intrinsic smoothness, and support inclusion remain intact.

## Six corresponding annotations in four consumers

Removing only the listed annotations from each new consumer reproduces its prior c8ca content byte-for-byte:

- CompactReference: two `(E := Fibre)` annotations, for negative and positive reference constructors. Fibre is the existing dart-indexed product of two-dimensional real Euclidean spaces, the model already present in Iₛ and in the explicit cotangent target.
- MovingReference: two `(E := Fibre)` annotations, for negative and positive constructors. Fibre is the existing `((ℂ × (Plane × Plane)) × (D → Plane))`, retaining the planar component, both trace factors, and every dart component.
- ReferencePhase: one `(E := E)` annotation in OriginalReferencePhase.physical_covector_smooth.
- PaperPhaseContract: one `(E := E)` annotation in OriginalPhysicalPhaseSlice.covector_smooth.

These six changes address the same expected-type inference pattern as the reported ReferenceComponentTest failure. They are preventative source repairs in the blocked consumers; this review does not claim that all six locations previously emitted separate compiler errors.

Both structure fields still assert smoothness of the same intrinsic section over the same physical strip. Their selected tube, test, neck, shifts, full original radius, physical inverse chart, literal source, normalized covector, whole-region pullback, and same-original-gauge continuity clauses remain unchanged. The retained paper families and all nine case branches are untouched.

## Inventory and runtime boundary

No public declaration name, declaration kind, import, theorem hypothesis, structure field, or required audit row is added or removed. The annotations clarify the intended model in existing result/field types. At source level the required inventories remain primary 33 owners / 258 heads / 55 expanded definitions and integration 34 owners / 265 heads / 57 expanded definitions. The audit source and its checking logic are unchanged.

Root can carry these exact six blobs into the intended repair descendants and use the preserved prerequisite cache for the full selected integration check. This report does not verify a future descendant tree before it exists, nor does it promote an incremental pass to fresh acceptance.

The separate `3b4cec3` focused lane still pins the earlier failing 533 versions and remains untriggered. The warm full integration rerun should be assessed from its actual event source, unchanged common receipts, all selected outputs, complete audit transcript, and independent elaborated-type/contract review. Further compiler failures remain possible until that work completes.
