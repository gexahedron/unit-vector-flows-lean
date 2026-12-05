# Complete original graph-disc endpoints and prescribed transports

Date: 5 December 2026. Manuscript: R45, §5, `lem:round-disc-regularity`.

**Verified contribution.** The 35 additive Lean sources passed strict checking and the exhaustive actual-origin axiom audit. The two remaining endpoint construction actions and their aggregate are Formalized; the original node statements and prerequisites are unchanged.

This contribution assembles complete analytic marked-disc endpoints for the original vertex and mixed-stage graph branes, and transports those endpoints using the actual Hamiltonian time-one maps and prescribed boundary structures of the same ordinary family. It completes the physical compatibility work left after the intrinsic evaluation construction: original embedded tangency, the represented state derivative, and uniform two-sided frame bounds must all hold on the same section that already carries its regular operators, marked quotient chart and evaluation.

## The original universal endpoint contract

The principal native results are [`graphVertexDiscEndpointAcceptance`](../../JainFirst/Floer/GraphDiscEndpointAcceptance.lean) and [`graphStageDiscEndpointAcceptance`](../../JainFirst/Floer/GraphDiscEndpointAcceptance.lean). Their conclusions use the existing `DiscEndpointAcceptance` contract, the original round almost complex structure, the original native Maslov function and the prescribed original boundary point. The finite Sobolev exponent satisfies `q > 2`.

For every point of the original Maslov-two evaluation fibre, the construction retains its full integral relative class and original conformal quotient point, chooses a mark-one representative of that same point, and constructs the complete existing `DiscEndpointChart`. The final theorems assume no separate physical-geometry, evaluation-rank, Fredholm, regularity or chart-existence premise.

The actual chart includes its completed source, open neighbourhood, represented smooth core, nonlinear physical map, tangent frame, nonlinear CR residual, full derivative, marked normalization, physical source-orbit vectors, marked zero chart and intrinsic boundary evaluation. Its full Fredholm index is the intrinsic dimension of the original brane plus two. Its actual normalized derivative is onto, with index equal to that original intrinsic dimension; the derivative of the actual intrinsic evaluation is onto on that same normalized kernel.

The coverage theorems are [`exists_graphVertexNativeFibreEndpointSection_intrinsic`](../../JainFirst/Floer/GraphVertexDiscEndpointCoverage.lean) and [`exists_graphStageNativeFibreEndpointSection_intrinsic`](../../JainFirst/Floer/GraphStageDiscEndpointCoverage.lean). Their quantification is over the original entire fibres. The active trine, both hemisphere branches, both active dart positions and all inactive factor types are included. A fully replaced stage uses the established emptiness of its original Maslov-two fibre.

## The three physical conditions on the same section

[`GraphDiscEndpointGeometry`](../../JainFirst/Floer/GraphDiscEndpointGeometry.lean) contains exactly the three physical clauses of the previous `GraphDiscPhysicalGeometry`. It permits the section to retain its literal original support expression. The final acceptance theorem separately supplies the equality with the original brane's support, and an equivalence with the previous physical certificate is proved when the support is expressed as that range.

| Condition | Exact content |
| --- | --- |
| Boundary tangency | At every represented core state and boundary parameter, membership in the frame plane is equivalent to the original `BraneData.TangentAt` predicate. |
| State variation | A smooth represented raw jet gives the manifold derivative of the actual state line; its value is the inverse of that same frame applied to the represented zeroth-order value. |
| Uniform bounds | One positive constant controls the frame and its inverse throughout the retained open neighbourhood and closed disc, in the original tangent model norm. |

No alternate residual, physical map, tangent predicate, normalization or quotient is introduced. Open restrictions retain all these data and the same intrinsic evaluation. The final attachment restricts once to a common open neighbourhood where that evaluation has its physical lift in the original brane chart.

### Constant and active factors

The constant trine and antidiagonal constructors retain their original adapted coordinates until the physical conditions have been attached. Their smooth embeddings and ambient inclusion norm identities are proved for the concrete branes. The scalar equator retains its canonical section. The paired equators use the same selected physical product tube as their retained intrinsic evaluation.

The active trine uses the original off-shell chart and retains its exact map and frame when attaching the marked section. The hemisphere constructors use the actual native scalar variation. The outer hemisphere is transported by the original reciprocal target rotation, with the original equator tangent predicate and the same frame bound. The stage pair then combines the active hemisphere with the constant equator in the prescribed dart order.

Key sources: [constant round factors](../../JainFirst/Floer/GraphConstantDiscEndpointRound.lean), [equator pair](../../JainFirst/Floer/GraphConstantDiscEndpointEquatorPair.lean), [active trine](../../JainFirst/Floer/GraphActiveDiscEndpointGeometry.lean), [hemisphere geometry](../../JainFirst/Floer/GraphHemisphereDiscEndpointGeometry.lean), [reciprocal geometry](../../JainFirst/Floer/GraphHemisphereDiscEndpointReciprocal.lean), and [active stage factor](../../JainFirst/Floer/GraphActiveDiscEndpointStageFactor.lean).

### Products and the actual graph regroupings

The [product branes](../../JainFirst/Floer/GraphDiscEndpointBranes.lean) use literal products of the original intrinsic carriers, atlases and embeddings. The [tangent lemmas](../../JainFirst/Floer/GraphDiscEndpointTangent.lean) split the original embedded tangent predicate using actual preimage points and derivatives of those embeddings.

The [two-factor](../../JainFirst/Floer/GraphDiscEndpointProductGeometry.lean) and [finite-product](../../JainFirst/Floer/GraphDiscEndpointPiGeometry.lean) constructions work on the supplied section's literal map and frame, with its own neighbourhood and represented core. They read the original factor raw jets from the same completed source. Uniform bounds follow from the finite family of factor bounds; the argument uses the actual product norm. It does not assert compactness of the completed infinite-dimensional source.

The [regrouping theorem](../../JainFirst/Floer/GraphDiscEndpointRegroupGeometry.lean) uses the actual regrouping diffeomorphism and its proved derivative. With the original linear isometry `R`, the retained frame is the literal conjugate by `R`, and the bound is preserved. The boundary tangent bridges identify the original [vertex](../../JainFirst/Floer/GraphVertexDiscEndpointBraneTangent.lean) and [stage](../../JainFirst/Floer/GraphStageDiscEndpointBraneTangent.lean) embeddings with those same products, including their original intrinsic preimage witnesses.

The [vertex assembly](../../JainFirst/Floer/GraphVertexDiscEndpointAssembly.lean) and [stage assembly](../../JainFirst/Floer/GraphStageDiscEndpointAssembly.lean) receive factors selected jointly with their physical certificates and evaluations by the corresponding [vertex](../../JainFirst/Floer/GraphVertexDiscEndpointFactors.lean) and [stage](../../JainFirst/Floer/GraphStageDiscEndpointFactors.lean) factor constructors. They preserve the selected product tube, source normalization, full and sliced derivatives, marked quotient chart and intrinsic evaluation through the original dart regroupings and the final literal centre/support identities.

## Full endpoint attachment

[`graphDiscEndpointChart_of_retainedSection`](../../JainFirst/Floer/GraphDiscEndpointAttachment.lean) fills the original complete endpoint record from one retained section, its physical certificate and its actual intrinsic evaluation. It derives the common ambient open restriction from the evaluation's open slice neighbourhood. The physical source-orbit equations, quotient representatives and mark-one evaluation are those of that same section.

The operator assembly uses the actual full and sliced CR derivatives and the actual Fréchet derivative of the evaluation. The regularity, index and kernel-rank arguments therefore apply to the functions appearing in the endpoint chart itself.

## Actual Hamiltonian-image endpoints

[`graphDiscEndpointChart_transport`](../../JainFirst/Floer/GraphDiscEndpointTransportChart.lean) transports the full original chart under a prescribed diffeomorphism of the finite sphere product. Its target structure is exactly the pushed source structure. It retains the completed source, nonlinear residual, source slice, source-orbit vectors and intrinsic evaluation coordinates; it transports the physical map, frame, original full relative class and marked zero chart together.

The frame bounds are proved from the actual finite sphere product's smooth ambient inclusion and radial extension of the diffeomorphism and its inverse. Compactness is used only on that finite-dimensional compact physical ambient manifold. The [bound theorem](../../JainFirst/Floer/GraphDiscEndpointTransportBounds.lean) includes the empty index type and introduces no separately assumed derivative bound.

[`graphDiscEndpointImageAcceptance`](../../JainFirst/Floer/GraphDiscEndpointTransportAcceptance.lean) covers the entire original transported Maslov-two fibre. It pulls a target point back through the actual marked quotient homeomorphism, applies the native endpoint theorem to that source point, and transports the resulting same representative and chart. Equality of full integral relative classes is retained throughout.

The Maslov convention is the repository's existing `imageMaslov`: the original source determinant index transported through the actual inverse full relative-class map. These theorems do not identify it with an independently defined target determinant. A downstream consumer choosing another determinant presentation would need its own naturality or calibration lemma. This is the same convention used by the existing native graph-disc transport and ordinary potential results.

## The prescribed boundaries of the same ordinary family

[`GraphDiscEndpointOrdinary`](../../JainFirst/Floer/GraphDiscEndpointOrdinary.lean) applies these endpoints to the actual member `P.data s` of the existing `OrdinaryStageFamily`, using its prescribed frozen boundary structures.

| Frame and boundary | Analytic brane and structure |
| --- | --- |
| Original lower / upper | Original vertex / stage brane with that datum's actual frozen structure. |
| Final-time lower | Original vertex carrier and atlas, embedding moved by that datum's forward time-one map, with the actual final-frame lower structure. |
| Final-time upper | Original stage brane with the actual final-frame upper structure. |
| Initial-time lower | Original vertex brane with the actual straightened lower structure. |
| Initial-time upper | Original stage carrier and atlas, embedding moved by that datum's inverse time-one map, with the actual straightened upper structure. |

The exact source-pullback identity for the final-time lower structure is a public theorem. The family member, time-one map, target structure and boundary supports are those already prescribed by `P`; the construction introduces no new family member or almost complex structure selector. The coefficient `BackgroundBrane` objects used by the existing potential calculation have these same supports; the analytic `BraneData` retains the original intrinsic carrier and atlas and composes its embedding with the prescribed map.

## Correspondence with the manuscript

The reviewed R45 §5 lemma treats products of triangle Lagrangians, equators and antidiagonals, the constant-disc kernel, regularity and marked evaluation submersion, and Hamiltonian images with the transported structure. The constructions here supply complete local analytic endpoint charts for the actual graph specializations required by that argument.

The proof uses the already formalized explicit factor operators and their kernels, then retains all physical and intrinsic data through products and transports. It provides an explicit analytic route to the required geometric result. It does not claim a general theorem for every homogeneous Lagrangian or declare a new global manifold structure on all of `DiscModuli`.

Independent review has found no discrepancy in this scope that requires a mathematical change to the manuscript. The R45 TeX source remains unchanged. This contribution does not by itself complete the unconditional Jain theorem: the remaining gluing and collar constructions, compactification and finite-count conclusions retain their own obligations and parallel work lanes. The latest upstream contributions on proper-stage zero recovery and energy finiteness are preserved.

## Verification and integration

All 35 additive Lean sources passed strict local checks at their exact final source, configuration, direct-import and five-output hashes. The exhaustive audit covers 478 declarations, including 304 private declarations and 93 explicitly required public heads, in 33 implementation origins. Recursive axioms are exactly propext, Classical.choice and Quot.sound. Independent mathematical, original-object, same-witness, manuscript and exact-scope source review passed. See evidence/graph-disc-endpoints.json.

Every additive source passed warning-as-error checking at its exact final source, configuration, direct-import and five-output bytes. The exhaustive actual-origin audit recursively checks all implementation declarations, including private and generated declarations. Every reachable inherited project source is unchanged and has either a direct compiler replay or exact-byte producer results reused from the registered parallel worktree. Reused results retain verbatim producer receipts/logs and complete logical input/output path bijections; they are not new local compiler invocations. Inherited checks were not warning-as-error checks. Pinned external dependencies were restored from the existing caches. This is not a fresh whole-repository or external-dependency source rebuild.

The exact inherited project dependency frontier contains 1974 unchanged sources: 1940 directly replayed here and 34 checked by the parallel producer with exact-byte results reused here. All 7383 pre-existing Lean source files are preserved relative to integrated main `f243d2a76aa8f1ec0120ac12c915691c270c0540`. The upstream recovery, energy and base-stage contributions are retained. The final frozen-geometry build and transition check are recorded in [the blueprint postflight](graph-disc-endpoints/blueprint-postflight.json).

The complete [machine-readable receipt](graph-disc-endpoints.json) links the strict compiler logs, source/output hashes, exhaustive axiom inventory and independent reviews.

## Next paper-near bridge

The minimal-disc smoothing-index action now has all its prerequisite actions Formalized, but its own native attachment remains Open. The [consumer diagnostic](graph-disc-endpoints/reviews/disc-face-next-bridge.md) identifies a shorter possible route for nonempty stages: use the existing relative-index theorem for the literal retained strip derivatives, after proving the actual corrected smoothing's full relative class differs from the same stationary reference by the attached Maslov-two disc, and identifying index zero for that exact retained reference. The base stage retains its separate scope. This is a source-level reduction of the next task, not a proof of its missing geometric class-surgery or smoothing attachment.
