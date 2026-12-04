# Final scope review: native graph-disc full regularity

## Decision

**PASS for promotion of exactly two existing blueprint nodes:**

1. `round-minimal-disc-charts--remaining-full-operators`.
2. `round-minimal-disc-charts--remaining-full-index`.

The final thirty implementation modules construct an actual full native nonlinear section and its full Fredholm derivative for every original Maslov-two evaluation-fibre point on the fixed round graph vertex brane and every graph stage. The derivative is onto, and its index is the intrinsic dimension of the same original brane plus two. This satisfies the two quoted statements below without a hypothesis asserting the desired regularity or index of a graph-product operator.

**Keep the following nodes Open:** `round-minimal-disc-charts--remaining-sliced-operators`, `round-minimal-disc-charts--remaining-sliced-index`, `round-minimal-disc-charts--remaining-slice-onto`, `round-minimal-disc-charts--remaining-marked-quotients`, and `round-minimal-disc-charts--remaining-evaluation-rank`. Aggregate native endpoint, graph-endpoint regrouping and prescribed-image obligations also receive no promotion from this review.

The packet provides substantial strictly checked support for the normalized restrictions, but it does not construct the required original conformal-quotient attachment. The AE physical-source-orbit jet identities must also be retained with the selected whole-product map and frame before the marked endpoint contract can be discharged.

No manuscript correction is required by these results. The remaining discrepancy is between a partially completed formalization and the larger mathematical lemma, not a contradiction to the lemma.

## Review identity and evidence boundary

- Reviewer: the `disc_marked` team agent, performing the requested final mathematical scope review.
- Workspace: `/workspace/scratch/bcb6a7a40122/unit-vector-flows-lean`.
- Date: 4 December 2026, Europe/Berlin client date.
- Repository HEAD observed during the final source inventory: `4e0a75f06f9b2c8974bd3d4e189e82bcc8928583`.
- Reviewed implementation set: exactly the thirty implementation modules publicly imported by `JainFirst/Floer/GraphDiscRegularityAudit.lean`. The audit module is additional and is not included in the count of thirty implementations.
- The source hashes at the end of this report bind the conclusions to the reviewed working-tree files; an unrelated later HEAD movement does not substitute different source contents for that inventory.
- The coordinator reports strict success for all thirty implementations. This review did not run additional builds. Build receipts, source/import/output lineage and the final exhaustive public/actual-origin/axiom audit are separate evidence and must accompany promotion.
- Authorship disclosure: this reviewer implemented nine of the slice-support modules. The `paper_audit` agent separately reviewed those nine complete sources and reported PASS at their stated scope. This reviewer independently examined the constant-factor package, actual graph consumers and the proposed scope of promotion. This document does not mislabel self-review as an independent proof review of those nine modules.
- This review changed no Lean source, manuscript, blueprint file or Git state. It writes only this requested scratch report.

## Exact statements under review

The frozen full-operator statement in `blueprint/milestones.json` is:

> Prove Fredholmness of the actual full native operators for the remaining required branches.

The frozen full-index statement is:

> For each remaining required product-disc branch, the derivative of its retained original nonlinear section has index dim(L)+2.

The latter explicitly requires the identical actual branch representative, finite exponent q > 2, completion, physical tube/map/frame and nonlinear section, with the dimension of that same graph brane. The source scope is inherited from `remaining-actual-classes`: the same finite graph and incidence numbering, original `vertexConstraint` or `edgeStage s`, fixed `potentialProductStructure`, original integral class and independently constructed `mixedStageDiscMaslov`. Hamiltonian-image transport is separately identified there. This review does not broaden the candidate full-operator nodes to arbitrary tame structures or to all endpoint clauses in the paper.

The new simultaneous constructors satisfy the required witness discipline by selecting an enriched regular section first. Its inherited `GraphDiscSection` is the physical section to retain for subsequent use. These results are not a claim that every arbitrary, independently chosen earlier `GraphDiscSection` is regular, nor do they identify unrelated existential choices. No such identification is needed when the enriched record is selected once and projected for the previously established section obligations.

## Why the full native operator and index are proved

### The operator is tied to one actual nonlinear section

`GraphDiscSectionRegularity.lean` defines `GraphDiscRegularSection` as an extension of the existing physical `GraphDiscSection`. It retains the original native source, finite-radius tube, dense represented core, map, frame, boundary support and nonlinear residual. Its additional fields are the bounded full operator, `HasFDerivAt residual linearization 0`, Fredholmness, surjectivity and the numerical index equality. `GraphDiscRegularSection.fderiv_zero` identifies this retained operator with the actual Fréchet derivative.

Consequently, a Fredholm operator on an unrelated space or an operator with a matching integer index cannot by itself inhabit the result. The constructors prove the derivative identity for the retained residual using the same source and target maps that define that residual.

### Constant factors are reduced to scalar Cauchy–Riemann operators

The five constant-factor modules give a genuine construction rather than assuming regular constant factors:

- `GraphConstantDiscCoordinates` constructs real-pair-to-complex coordinates, proves that the standard complex structure is carried to multiplication by i, and proves exact equivalence between the actual horizontal tangent plane and the scalar real boundary lines. The horizontal range assertion follows from injectivity and the equal finite dimensions.
- `GraphConstantDiscLinearization` differentiates the actual variable-coefficient nonlinear residual. At the constant centre, the derivative of its coefficient multiplies the zero source derivative, leaving the constant-coefficient Cartesian operator on the same completed three-slot raw source.
- `GraphConstantDiscFredholm` proves literal conjugacy to a finite family of scalar real-boundary operators. The proof checks the value and both Cartesian derivative slots and the actual Lp target, rather than transporting only an abstract index. The scalar onto Fredholm theorem supplies the full index equal to the real boundary dimension.
- `GraphConstantDiscRegularSection` constructs the physical tube, boundary condition, frame, residual and derivative from one adapted chart. In the totally-real specialization, the required boundary-plane equivalence and standard complex-structure identity are derived from the actual totally-real embedding and its adapted chart. They are not hidden regularity assumptions.
- `GraphConstantRoundRegularity` specializes this construction to the original trine inclusion and coupled antidiagonal embedding. The supports and tangent-image completions remain literal. Their indices are three and two respectively. The original constant equator operator, retained by `GraphActiveDiscRegularity`, has index one.

This verifies the constant full-operator part required for the graph applications. The package does not export the further assertion that every kernel vector is read by evaluation as an original constant tangent section, or a classification of all nearby nonlinear constant-factor zeros.

### Active factors retain their original physical sections

`GraphActiveDiscRegularity` uses the actual hemisphere and constant-equator residuals and their known derivatives. It covers both hemispheres and every original phase. The active hemisphere has full index three. The trine construction selects one `RoundTrineDiscOffShellChart`, retains its nonlinear residual and its own derivative proof, and obtains full index five from the original trine operator theorem. It does not choose a new residual independently of that chart.

### Product and regrouping constructions preserve the derivative

`GraphDiscPiRegularity` proves that the finite block operator is onto and Fredholm, computes its kernel as the product of the actual factor kernels, and sums their indices. `graphDiscPiDerivative` uses the original three-slot native domain equivalence and the actual finite-product Lp equivalence. `graphDiscPiResidual_hasFDerivAt` differentiates that same assembled residual.

`GraphDiscPiRegularSection` retains one family of factor sections and simultaneously constructs its product tube, map, frame, residual and derivative. `GraphDiscProductRegularity` does the analogous binary construction, needed for paired darts. `GraphDiscRegroupRegularity` conjugates the source through the actual raw-domain equivalence and the target through the literal Lp action, transports the physical map and frame through the specified manifold diffeomorphism, and proves the derivative by the chain rule. Fredholmness, onto-ness and the index are transported by those same equivalences.

The original graph applications discharge the complex-structure compatibility hypotheses using the prescribed product structure and its actual pullback. They do not posit a graph-product Fredholm certificate.

### All required original native fibres are covered

The actual applications are:

| Source family | Active contribution | Inactive contribution | Full index |
|---|---:|---:|---:|
| Clifford hemisphere branch on n sphere factors | 3 | 1 per inactive equator | n + 2 |
| Graph vertex branch | 5 | 3 per inactive trine | 3 card(V) + 2 |
| Graph-stage branch | 4 on the active edge pair | 2 per other edge pair | 2 card(E) + 2 |

`GraphVertexDiscRegularity` and `GraphStageDiscRegularity` prove centre-map and boundary-support equalities after the literal graph regrouping. Their final native-fibre theorems use the existing complete classification by the actual determinant Maslov index. They quantify over every original `MaslovTwoEvaluationFiber`, retain its integral relative class, return a representative of its exact original quotient point, and normalize its one boundary source mark to 1. The physical section is centred at that representative.

Every finite stage is included. The empty stage is the Clifford case. The fully replaced stage has no Maslov-two fibre by the existing classification; the universally quantified theorem handles that case without inventing a moving factor. No nonempty evaluation-fibre claim is inferred for an empty fibre.

`GraphDiscBraneDimensions` proves that the intrinsic model-space dimensions of the retained native branes are `3 * card V` and `2 * card E`. These are equal to the number of original dart factors. `GraphDiscNativeRegularity` then exports the decisive statements:

- `exists_graphVertexNativeFibreRegularSection_intrinsic`.
- `exists_graphStageNativeFibreRegularSection_intrinsic`.

They give a `GraphDiscRegularSection` on the original native fibre representative with index `Module.finrank` of the same actual brane model space plus two. These theorem heads, with the record fields, are the appropriate terminal evidence for the two candidate promotions.

## Why marked-slice nodes remain Open

### What the new normalization actually proves

`GraphDiscSliceNormalization` retains a bounded slice map to R² and two specified full-kernel vectors mapped to its standard basis. From this data it proves codimension two, Fredholmness of the literal restriction, an index decrease of exactly two, and surjectivity by subtracting those same kernel vectors from a full preimage. Its derivative theorem restricts the same nonlinear residual.

The active normalization constructors select the original trine and hemisphere vectors. Pi, binary left/right-active and regrouping constructions preserve them through the actual completed source maps. The final Clifford, vertex and stage sliced-section constructions select the active witness first and retain it with the other factors and the nonlinear section. They therefore provide substantial same-witness support: the retained normalized full derivative has index dim(L)+2, its algebraic restriction has index dim(L), and that restriction is onto Fredholm.

### The AE physical orbit identities are additional data

The public `GraphDiscSliceNormalization` contract contains kernel and slice-basis equations. It does not contain the AE equality identifying each original raw orbit vector with the three-slot jet of the actual physical infinitesimal source reparametrization in the selected map and frame.

`RoundDiscEndpointChart` requires precisely such identities for the two source vector fields `1 - z^2` and `i * (1 - z)^2`. In its notation, the raw orbit must be the jet of the field obtained by applying the selected frame to the manifold derivative of the selected reference map in that source direction. Both derivative slots matter, and the identity must use the same selected physical map and frame.

Existing original active proofs and `roundTrineEquatorNativeOrbit_raw_physical` show how that geometry is established. The final graph records in this packet do not retain its whole-product Pi/regrouped form. A free covariance theorem, or observing that the implementation chooses the right vectors, would not by itself supply the missing identity in the exported selected endpoint data. The physical-source attachment therefore remains a genuine formal obligation.

### A zero-space decomposition is not an original conformal-quotient chart

`GraphDiscPiMarkedChart` proves an exact homeomorphism between the whole sliced nonlinear zero set and the product of the active sliced zero set with all inactive nonlinear zero sets. It also proves readback in the original raw completed coordinates. This is a useful decomposition of the actual equation.

It does not recover every nearby completed zero as an actual disc in the prescribed integral class, identify its precise original conformal orbit, or construct the required open partial homeomorphism into the native marked quotient. In particular, the constant-factor full Fredholm theorem is not a classification of all nearby constant-factor nonlinear zeros. The pre-existing classwise evaluation homeomorphisms concern the actual conformal quotient and do not supply a map from these completed nonlinear zero spaces into it.

The frozen `remaining-sliced-operators` node explicitly depends on `remaining-marked-quotients`. Its statement is Fredholmness of the **actual marked sliced native operators**, and the two further sliced index/onto nodes require that same actual marked slice. The normalized-restriction results must therefore be recorded as support while all three nodes stay Open. No dependency or frozen statement should be weakened to promote them.

### Evaluation is a separate derivative assertion

Neither a classwise evaluation homeomorphism nor finite-dimensional kernel/index information proves marked-evaluation surjectivity on the actual sliced kernel. The current packet does not construct and differentiate the lifted evaluation in the original brane chart and establish its surjectivity on that same kernel. The evaluation-rank node remains Open. The larger `DiscEndpointChart` also contains further tangent/frame and state-variation compatibility requirements that are not discharged by the new regular-section record.

## Correspondence with the manuscript

The relevant local source is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, lemma `lem:round-disc-regularity`. It states regularity and one-boundary-mark evaluation submersivity for Maslov-two discs on products of triangle Lagrangians, equators and antidiagonals; it additionally describes the constant-disc kernel and Hamiltonian-image transport.

The new packet proves the actual full regularity/index clauses for the required fixed-round graph branches by explicit factor reductions and literal product assembly. This is consistent with the paper's homogeneous-regularity argument. It does not formalize the whole lemma merely by proving those clauses: the constant kernel/evaluation identification, original marked quotient attachment, marked evaluation derivative, and prescribed-image endpoint applications require their own retained-data proofs.

No statement examined in the implementation contradicts the paper, and no hypothesis was discovered that forces a change to the manuscript lemma. The appropriate action is an exact two-node proof-map promotion with explicit residual obligations.

## Reviewed source inventory

All paths below are under `JainFirst/Floer/`. These are the thirty implementations imported by the final audit source. SHA-256 values bind this review to the inspected contents.

| File | SHA-256 |
|---|---|
| `GraphActiveDiscRegularity.lean` | `802eb9d94c6a932d51d9fac6218db18121d58c999f333cbc51dbc19a679a1d46` |
| `GraphActiveDiscSliceNormalization.lean` | `da33aed4f66dbce77cb8f78d4e880caf15956a353983f5d5124d9f36d3e54845` |
| `GraphActiveDiscSlicedSection.lean` | `515c4632d3178a4da394ec9d9a5ff072d08a6e8e81c0234b8754de11e22f524b` |
| `GraphCliffordDiscRegularity.lean` | `1938b13017087d8eb282673b3b64fc6da109b075d1bdf4380ec8ce45e1f643d4` |
| `GraphCliffordDiscSlicedRegularity.lean` | `1d49f30bf5bfea107fbb13ae5b5a03d0eab1789987e88d8c33b079b9e86f1c85` |
| `GraphConstantDiscCoordinates.lean` | `4dc1a83e1cd1167fd7cf6c0e8d4356cf80aa04a987aaefc58bbf68ec13d4f1a7` |
| `GraphConstantDiscFredholm.lean` | `ca88bd163fa8a41ea53603a6285b78e11813bc41eb3fe491860bf1f726d9e79c` |
| `GraphConstantDiscLinearization.lean` | `51e2869c5bcc25878d8399926cff8acfec9c5a6a11d243e4c9a310081becf471` |
| `GraphConstantDiscRegularSection.lean` | `cba4d31352fd125bfbad3425ed7462d9a4fd7dd0f1056d7c9e861f5247935149` |
| `GraphConstantRoundRegularity.lean` | `e468f6d4df0e6e6772a6e9ccfd41b90648e0247556fa6bcf68fef57f6947e96e` |
| `GraphDiscActiveFactor.lean` | `90d5ffbee4668a63fa19c340b7ce8029f1113d7b54293bd02c47f02e083cc430` |
| `GraphDiscBraneDimensions.lean` | `76439bc6f43869be018421488f9502ee1613e15962f12eb21eb709c9564c0424` |
| `GraphDiscNativeRegularity.lean` | `80b19d5832e4985b68cc27c67f53ca0b6f3824317fa6475f6be4b216dba0b414` |
| `GraphDiscPiMarkedChart.lean` | `066aead537b32fc83c5b64ed80a445787b2b3f53f9cd89db9e3a6e36d2295c5c` |
| `GraphDiscPiRegularSection.lean` | `44a346e3a5c0d73cc235e9be0f0824be6919f846d997ba81f6e9531c9c21a3a6` |
| `GraphDiscPiRegularity.lean` | `69ffebf932c14f1874a42bb7875afca2ab68b8a4d7ccbd6eacf7256f1eca5ecb` |
| `GraphDiscPiSlicedRegularity.lean` | `77f1b0a36c228dc9289f0f79a7b4b903824439fb57df2bbd0ce6f79d81e70f90` |
| `GraphDiscPiSlicedSection.lean` | `7051fdc894b975e6995eae90d586ba403984a839e26696444680872c0bed92b9` |
| `GraphDiscProductRegularity.lean` | `cb8e8fd9d85711e24b542d4b47ba61840af89854745c53ea3657bc1b7910752d` |
| `GraphDiscProductSlicedSection.lean` | `6df806dce2bc1014f342451f3771af37715c244d3b252ac4b2d81b5ef2304810` |
| `GraphDiscRegroupRegularity.lean` | `7879f317c8151a5c0b11a1bc30683c0ed23340385424e0ff9da1663d6434d6cf` |
| `GraphDiscRegroupSlicedSection.lean` | `e5531bce24cb1c242524e09a58460c7a10c14d65dc277604f40699c451a7c93a` |
| `GraphDiscRightSliceNormalization.lean` | `c8b5ccdf290d552805068fe819489efad85e85cb3c312039d9c82fa1bddfa99d` |
| `GraphDiscSectionRegularity.lean` | `d70e58c92a4af5f8240f62eba8c42b82fa64e6a1733ab67fefd8259373a3d642` |
| `GraphDiscSliceNormalization.lean` | `8f6773da0552f92ea0490e52a9d65d6d21937be90a1aa284292209b7bdbbdb4e` |
| `GraphDiscSlicedRegularSection.lean` | `0dfb3861dda220f0a382f50d74e10d3af399054bfbac3fc1c4477c0fd45e4c33` |
| `GraphStageDiscRegularity.lean` | `9a6e4b4583320ea672f2b4ee33e79266c220ba166e51b0226ca5aa93d1d08db6` |
| `GraphStageDiscSlicedRegularity.lean` | `7b72bbf8884b719f14bdaf2133d6c7af3f9ff3bc09e2ee8698bc2dfed76345fd` |
| `GraphVertexDiscRegularity.lean` | `8aeca2022fd9b5a411993c2f5cf3ba6252ae4f8e5d75935fdad53f782615cf30` |
| `GraphVertexDiscSlicedRegularity.lean` | `889ebba06d23162946f72092ebb41f3703e09c22f6f0a819002219e81d63ccb0` |
