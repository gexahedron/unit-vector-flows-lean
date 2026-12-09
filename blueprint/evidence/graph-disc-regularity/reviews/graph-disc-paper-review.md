# Independent paper-correspondence review: graph-disc regularity

**Review date:** 4 December 2026.  
**Reviewed checkout:** `/workspace/scratch/bcb6a7a40122/unit-vector-flows-lean`.  
**Scope:** the final 30 implementation modules imported by `JainFirst/Floer/GraphDiscRegularityAudit.lean`; no source changes or repeated compilation were performed for this review.

## Verdict

**PASS for the precise remaining full-operator and full-index attachments for the original round graph branches. No paper correction is indicated by these sources.**

The constructions prove properties of the actual retained physical nonlinear section on its original completed source. They do not merely supply operators with the expected numerical indices. Every original native Maslov-two evaluation-fibre point at the vertex brane and at every intermediate edge stage receives such a section, with the original relative class and quotient point retained. The final index is the intrinsic dimension of that same native brane plus two.

There is additional, substantive progress on the two-dimensional source normalization: the derivative restricted to the retained original slice is Fredholm, onto, and has index reduced by two. This does **not** complete the remaining native marked-quotient charts or their evaluation-submersion theorem. Those blueprint obligations should remain open in their current geometric formulation.

## Exact manuscript claim

The relevant R45 manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §5, **The vertex factor**, lemma **Round disc regularity**, label `lem:round-disc-regularity` (beginning at source line 2293 in the reviewed tree).

The lemma asserts regularity of every Maslov-two disc on a product of triangle Lagrangians, equators and antidiagonals in round spheres; surjectivity of one-boundary-point evaluation; the constant-disc kernel description as constant tangent sections, together with surjectivity; and transport to Hamiltonian images with the transported complex structure. Its proof reduces regularity to homogeneous Lagrangians and cites Evans–Lekili, Lemma 3.3.1.

The new code gives a more explicit factorwise proof for the graph applications required by the chosen proof route. It reuses the established moving-trine and moving-hemisphere operators, constructs the missing constant-trine and constant-antidiagonal operators, forms actual native products, and transports them through the literal graph coordinate regrouping. This is compatible with the manuscript's claim and does not require the manuscript to adopt the implementation's coordinate choices.

| Manuscript clause | Scope of this batch |
| --- | --- |
| Maslov-two disc regularity | Actual onto Fredholm derivatives are constructed for every original graph vertex/stage native fibre point, at a normalized representative. Both hemispheres and all original phases are included. |
| Constant-disc surjectivity | Proved for the missing actual trine and antidiagonal factors; inherited for constant equators. The source plane is the actual embedded tangent image. |
| Constant-disc kernel equals constant tangent sections | The new batch gives exact scalar conjugacy, Fredholmness and index, but does not export the full geometric kernel/evaluation identification for all these constant factors. Do not treat this clause as newly completed. |
| Boundary evaluation is a submersion | Remains a separate attachment. Existing topological evaluation homeomorphisms are used to identify native quotient representatives; they do not prove differential surjectivity. |
| Hamiltonian images with transported structure | The section-transport mechanism preserves the actual equation when supplied its explicit intertwining identity. This batch's concrete graph applications concern the fixed round structures and their literal regroupings; it does not supply a new complete endpoint theorem for every arbitrary Hamiltonian image. |

The full index formula is the precise analytic obligation in `DiscEndpointChart` and the blueprint: for a Maslov-two branch, the unnormalized operator has index `dim(L) + 2`. The paper's regularity statement is not being replaced by a statement about an unrelated abstract index.

## Original data retained together

The principal native consumers are:

- `exists_graphVertexNativeFibreRegularSection_intrinsic`;
- `exists_graphStageNativeFibreRegularSection_intrinsic`;
- `exists_graphVertexNativeFibreSlicedRegularSection`;
- `exists_graphStageNativeFibreSlicedRegularSection`.

They use `MaslovTwoEvaluationFiber` with **`mixedStageDiscMaslov G φ none`** at the vertex and **`mixedStageDiscMaslov G φ (some s)`** at the stage. There is no substitute Maslov grading or compressed class label. For the input fibre point `a`, the selected representative has type `MarkedDisc … 1 a.1.val`; its original quotient satisfies `Quotient.mk _ u = a.2.val`; and its source mark is exactly `1`. Equality in that original quotient and the input fibre condition retain evaluation at the prescribed original point `p`.

The support is the literal `G.vertexConstraint` or `edgeStage s`, in the original `Dart E → UnitSphere` manifold with `potentialProductStructure (Dart E)`. The stage theorem has no exclusion of the empty stage. At a stage with no remaining Maslov-two discs, the original fibre quantification correctly has no inhabitants; no artificial moving factor is assumed.

`GraphDiscRegularSection` extends `GraphDiscSection`, retaining its neighborhood, represented smooth core, actual map, tangent frame, nonlinear residual, boundary condition and physical-residual identity. Its added field `hasFDerivAt_zero` identifies the retained operator as the derivative of **that same** residual. `GraphDiscRegularSection.fderiv_zero` exposes this equality directly. The source remains `RealCompactDiscW1p` on the original raw-jet completion, and the target remains the actual `Lp` space for the original disc measure.

The physical-residual identity is asserted on the represented smooth core, as in the original analytic construction. The new record does not quietly assert that every completed zero is already a smooth native holomorphic disc. That recovery is part of the remaining geometric work.

For the stronger sliced construction, the active factor is selected first together with its actual source normalization. `exists_graphDiscPiSlicedRegularSection_of_active` then chooses the other factors once and uses that same family for the tube, residual, derivative and slice. Binary products and graph regrouping carry those same data together. The full regular section is obtained by projecting this coherent stronger datum when a consumer needs the normalization as well.

**Witness boundary:** the result constructs and enriches one actual original section. It does not assert that every previously, independently chosen existential `GraphDiscSection` witness is regular. Nor should a consumer combine the full section chosen by one existence theorem with the slice chosen independently by another. The stronger sliced existence theorems already retain everything needed in one witness.

## Why the analytic attachment is substantive

### Missing constant factors

`graphDiscCoefficientResidual_hasFDerivAt_zero` differentiates the actual nonlinear coefficient residual. At the constant centre, the derivative of the variable coefficient multiplies the centre's zero first derivative. The resulting operator is exactly

\[
D\xi=\partial_y\xi-A(0)\,\partial_x\xi.
\]

`graphDiscConstantDerivative_regular` transports that actual operator, all three raw-jet slots, the actual boundary condition and the actual `Lp` target to finite scalar real-boundary Cauchy–Riemann blocks. This gives surjectivity, Fredholmness and the index equal to the real tangent dimension using `roundDiscConstantResidual_regular`.

In `exists_graphConstantDiscRegularSection_of_totallyReal`, the horizontal-plane equivalence is derived from the genuine adapted chart and injectivity of the embedded tangent map. `graphLinearRange_horizontal_iff` supplies the reverse inclusion using equality of finite dimensions. The round applications do not assume the missing geometric boundary identification. They obtain total reality from the existing Lagrangian embeddings and the taming round structures.

Consequently:

- `exists_graphConstantTrineDiscRegularSection` gives the original constant trine factor index **3**;
- `exists_graphConstantAntidiagonalDiscRegularSection` gives the original coupled antidiagonal factor index **2**.

### Active factors, products and intrinsic dimensions

The active trine uses its existing physical chart and `roundTrineAmbientResidualL_regular`, with index **5**. `graphCliffordFactorRegularSection` refines the existing physical sphere factor section: a moving hemisphere has index **3**, and a constant equator has index **1**. The reciprocal round rotation for the other hemisphere keeps the appropriate original map/frame/residual relationship.

`graphDiscPiResidual_hasFDerivAt` and the binary-product chain rule differentiate the actual product residual. `graphDiscPiDerivative_regular` computes the index of the actual operator on the original completion. `exists_graphDiscRegroupRegularSection` and its sliced counterpart transport source, target, physical map, support and derivative together. The explicit product-structure identities in the vertex/stage applications discharge the transport hypotheses.

| Required branch | Exact factor indices | Full index |
| --- | --- | --- |
| Vertex | One active trine of index 5; every other trine of index 3 | `3 * card V + 2` |
| Stage | One active equator pair of index `3 + 1 = 4`; every other equator pair or antidiagonal factor of index 2 | `2 * card E + 2` |
| Clifford | One moving hemisphere of index 3; other equators of index 1 | `card ι + 2` |

`graphDiscVertexBrane_dimension` identifies the literal vertex model dimension as `3 * card V`; `graphDiscStageBrane_dimension` identifies the actual `nativeStageBrane s` model dimension as `2 * card E`, for every stage. Their `_darts` companions identify both with `card (Dart E)` using the cubic incidence equivalence and the actual stage half-dimension theorem. The intrinsic native consumers therefore state **`dim(L) + 2` for the same brane**, rather than leaving an unrelated combinatorial count.

The geometric endpoints assume a finite real Sobolev exponent `q > 2`, the finite graph/incidence data and an actual original fibre point. They do not accept Fredholmness, surjectivity or the desired index as unresolved input hypotheses. The abstract product lemmas have appropriate factor assumptions, and the concrete graph theorems discharge them with the actual factor constructions.

## Exact status boundary

| Blueprint action | Review decision | Reason |
| --- | --- | --- |
| `round-minimal-disc-charts--remaining-full-operators` | **Can close** | Actual original graph full derivatives are constructed as Fredholm operators at every required native fibre point. They are also proved onto. |
| `round-minimal-disc-charts--remaining-full-index` | **Can close** | Those same derivatives have the intrinsic index `dim(L) + 2`; the stronger constructors retain the original normalized source slice in the same datum. |
| `round-minimal-disc-charts--remaining-marked-quotients` | **Remain open** | A local chart identifying the completed nonlinear zero slice with the original marked conformal quotient is still required. |
| `round-minimal-disc-charts--remaining-sliced-operators`, `--remaining-sliced-index`, `--remaining-slice-onto` | **Retain open under their current native-chart contract** | The same-source linear restrictions are already proved Fredholm, of index `dim(L)`, and onto; the remaining issue is their attachment to the missing actual native marked-quotient charts. Record this as precise evidence, without claiming the geometric attachment is finished. |
| `round-minimal-disc-charts--remaining-evaluation-rank` | **Remain open** | No final derivative-of-native-marked-evaluation theorem on the actual sliced kernels is supplied here. |

`GraphDiscSliceNormalization` keeps the actual bounded slice and two actual kernel vectors, with slice coordinates `(1,0)` and `(0,1)`. Subtracting these directions preserves the operator and proves surjectivity of the restriction; the codimension is exactly two. `GraphDiscSlicedRegularSection.sliced_regular` and `sliced_residual_hasFDerivAt` apply this to the derivative of the same nonlinear residual. The active trine and hemisphere normalizations use their existing genuine conformal source fields. Finite products insert zero vectors in inactive factors, so the two source directions are removed only once.

`graphDiscPiSlicedZeroHomeomorph` is a useful exact decomposition of the completed nonlinear zero set into active sliced zeros and inactive unsliced zeros, with their inherited subspace topologies. Despite its containing module's name, it is **not** a native conformal-quotient chart. It supplies neither smooth recovery of every completed zero, a local inverse from the original moduli quotient, nor the derivative/evaluation identification. The retained quotient representative at the centre and the pre-existing classwise evaluation homeomorphism do not supply those missing differential conclusions by themselves.

## Final source inventory and review scope

All 30 final implementation sources were inspected, including the actual concrete graph applications and the witness selection code. The grouping below lists every implementation module; all paths are under `JainFirst/Floer/`.

| Group | Modules |
| --- | --- |
| Actual active factors and Clifford products | `GraphActiveDiscRegularity`, `GraphActiveDiscSliceNormalization`, `GraphActiveDiscSlicedSection`, `GraphCliffordDiscRegularity`, `GraphCliffordDiscSlicedRegularity` |
| Missing constant factors | `GraphConstantDiscCoordinates`, `GraphConstantDiscFredholm`, `GraphConstantDiscLinearization`, `GraphConstantDiscRegularSection`, `GraphConstantRoundRegularity` |
| Coherent records and slice algebra | `GraphDiscSectionRegularity`, `GraphDiscSliceNormalization`, `GraphDiscSlicedRegularSection`, `GraphDiscActiveFactor`, `GraphDiscRightSliceNormalization` |
| Actual products and regrouping | `GraphDiscPiRegularity`, `GraphDiscPiRegularSection`, `GraphDiscPiSlicedRegularity`, `GraphDiscPiSlicedSection`, `GraphDiscProductRegularity`, `GraphDiscProductSlicedSection`, `GraphDiscRegroupRegularity`, `GraphDiscRegroupSlicedSection` |
| Completed zero-set topology | `GraphDiscPiMarkedChart` |
| Concrete native graph consumers | `GraphVertexDiscRegularity`, `GraphVertexDiscSlicedRegularity`, `GraphStageDiscRegularity`, `GraphStageDiscSlicedRegularity`, `GraphDiscBraneDimensions`, `GraphDiscNativeRegularity` |

This is a mathematical source-correspondence review. Strict compilation, five-part artifact hashes, and the exhaustive recursive axiom/public-head audit are separate integration evidence; this review does not enlarge their source or dependency scope. The audit's intended inventory is 30 implementation origins, 569 declarations, 218 private declarations and 102 required public heads, allowing only `propext`, `Classical.choice` and `Quot.sound` recursively.

No discrepancy requiring a change to the R45 mathematical manuscript was found. The remaining limitation is the unfinished formal attachment of quotient charts and evaluation, together with the other explicitly broader clauses of the manuscript lemma; it is not evidence that the paper's stated theorem is false.

## Reviewed source fingerprint

- Ordered 30-source scope SHA-256: `d5078961fdae64240886477336a7b3a90f6a31b99883052270eb6f977643a2e6`.
- The scope hash is SHA-256 of the UTF-8 concatenation, in sorted module-name order, of `relative/path.lean`, a tab, that file's hexadecimal SHA-256, and a newline.
- Reviewed manuscript SHA-256: `c98555c82b9cb6a8b7f6b59d8440eb163c6be901d2e978c2f810b63a9fb1c74d`.
