# Operator and construction review: full graph-disc regularity

**Review date:** 2026-12-04.  
**Repository:** `gexahedron/unit-vector-flows-lean`, working tree `/workspace/scratch/bcb6a7a40122/unit-vector-flows-lean`.  
**Conclusion:** the new construction establishes the full-operator and full-index portions of the paper's `round-disc-regularity` endpoint for the original graph vertex and intermediate-stage Maslov-two evaluation fibres, with Sobolev exponent `q > 2`. The evidence does not establish all of §5 or the remaining native marked-moduli chart assertions.

## 1. The derivative belongs to the retained physical section

`GraphDiscSectionRegularity.lean` defines `GraphDiscRegularSection` by extending the existing physical `GraphDiscSection`. Its fields retain the tube, map, support, represented smooth core, nonlinear residual, and their physical compatibility, together with a continuous linear map on the same `RealCompactDiscW1p` source. The field `hasFDerivAt_zero` identifies that map with the actual derivative of the retained residual at zero. Fredholmness, surjectivity, and the index are properties of this same map; `fderiv_zero` makes the identification explicit.

The constructors build these data together. They do not select an arbitrary earlier section and attach a regularity claim for an unrelated operator. The original source completion and physical residual equation remain part of the resulting record.

## 2. Constant factors use the actual embedded tangent plane

`GraphConstantDiscRegularSection.lean` constructs its section from an adapted chart of the original totally real embedding. The final application takes the boundary plane to be the literal range of the embedding derivative. The equivalence between this range and the horizontal plane is proved using the derivative, its injectivity, and equal finite dimension; it is not an unproved hypothesis in the concrete trine or antidiagonal applications.

`GraphConstantDiscCoordinates.lean` identifies the adapted real pair with a finite family of complex scalars and proves that the standard complex structure becomes multiplication by `I`. `GraphConstantDiscLinearization.lean` differentiates the actual variable-coefficient residual. In the repository's convention its derivative at the constant centre is `dy - A(0) dx`; the differentiated coefficient term vanishes because the centre has zero derivative jet.

`GraphConstantDiscFredholm.lean` proves an exact source/target conjugacy with the scalar real-boundary operator. The proof follows the value, x-derivative, and y-derivative slots of the original completed raw jet and uses the actual `Lp` equivalence. Thus it proves regularity of the original constant operator, not only an operator of the expected index. The resulting constant trine and antidiagonal indices are respectively 3 and 2.

## 3. Products and regrouping preserve the same operator

`GraphDiscPiRegularity.lean` proves finite-product surjectivity and Fredholmness through the actual product map and a kernel-product equivalence, then computes the index as the sum of factor indices. Its source and target conjugations use the completed graph-disc source and the actual `Lp` split/join maps.

`GraphDiscPiRegularSection.lean`, `GraphDiscProductRegularity.lean`, and `GraphDiscRegroupRegularity.lean` retain these derivatives while constructing the corresponding nonlinear sections. The chain rule ties each derivative to its own residual. Regrouping uses the literal continuous linear source identification, target `Lp` equivalence, and ambient diffeomorphism; Fredholmness, onto-ness, and index transport along these equivalences.

## 4. Concrete original-fibre consumers and intrinsic indices

The active constructions use the previously established physical round-trine and hemisphere sections. Their indices combine with the constant factors as follows:

| Original branch | Factor calculation | Full index |
|---|---|---:|
| Vertex | One active trine of index 5; every other trine has index 3 | `3 * card V + 2` |
| Intermediate stage | One moving hemisphere of index 3; other scalar equator factors have index 1; each replaced edge contributes an antidiagonal factor of index 2 | `2 * card E + 2` |

`GraphVertexDiscRegularity.lean` and `GraphStageDiscRegularity.lean` regroup these factors into the original dart manifold, prove the original centre and support identifications, and construct a full regular section at every point of the original native Maslov-two evaluation fibre. The consumer statements retain the exact full relative class, the same marked quotient point, and the representative with source mark 1. Existing native class classifications and evaluation homeomorphisms justify that these explicit representatives cover the entire original fibre.

`GraphDiscBraneDimensions.lean` computes the dimensions of the literal original brane model spaces: `3 * card V` for the vertex brane and `2 * card E` for every native stage, each equal to `card (Dart E)`. `GraphDiscNativeRegularity.lean` therefore gives full Fredholm index `dim(L) + 2` for those same original branes. The stage theorem includes the empty stage; at a fully replaced stage, the existing classification handles the absence of an active Maslov-two branch.

## 5. Review and verification evidence

Independent source cross-review covered `GraphActiveDiscRegularity`, `GraphCliffordDiscRegularity`, `GraphStageDiscRegularity`, `GraphDiscBraneDimensions`, `GraphConstantDiscCoordinates`, `GraphConstantDiscRegularSection`, and `GraphConstantRoundRegularity`. I found their mathematical construction consistent with the full-operator/full-index scope above. I authored the principal product/regroup/vertex support or repaired the constant derivative/Fredholm proofs, so those portions are implementation review rather than independent authorship review.

The new `GraphDiscRegularityAudit.lean` passed strict Lean compilation with warnings treated as errors. It audited **30 actual implementation-module origins, 569 declarations, including 218 private declarations, and 102 explicitly required exported public heads**. It checks true module ownership rather than a namespace prefix and recursively permits only `propext`, `Classical.choice`, and `Quot.sound`. Exactly those three axioms occurred; no `sorryAx` or additional axiom occurred.

A separate strict probe using ordinary imports, without `import all`, confirmed public accessibility of the six full/intrinsic/sliced native-fibre endpoints and the six critical regular-section heads. Their printed recursive axiom dependencies were standard-three only. Evidence files are `graph-disc-regularity-audit.log`, `graph-disc-audit-inventory.json`, and `GraphDiscRegularityExportCheck.lean` / `.log` in `/workspace/scratch/bcb6a7a40122`.

## 6. Scope boundary

The sliced modules supply useful restricted-residual derivative, kernel-normalization, and index-drop equations. Those equations alone do not identify the chosen directions and slice with the actual native reparametrization action or establish native marked quotient charts. The physical orbit attachment, local quotient/marked chart construction, and the required evaluation-map assertions remain separate obligations. This review supports promotion of the full-operator and full-index nodes only; it does not support closing those remaining chart/slice nodes or claiming an unconditional proof of the entire paper.
