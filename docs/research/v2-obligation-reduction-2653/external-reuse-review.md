# External formalization reuse and the retained boundary-counting route

Date: 10 December 2026. Reviewer: external-reuse subtask 2653.

## Scope and accounting

This standalone review supersedes the earlier collar/parity recommendations in `external-reuse-and-derived-obligations.md` on branch `codex/simplify-external-reuse-2653`. The external repository findings below are retained, but the project-side contract is corrected to the route actually merged in PR 225.

The source-level review is pinned to `b8a70fa9593ce6608692b0c32701b776537c02a9`: **779 active nodes, 615 Proved, 155 Open and 9 Conditional**. PR #225 had already removed fourteen Open obligations and discharged five Conditional obligations at that checkpoint. The source links below retain their reviewed pins. This report is a source/type and dependency review, not a new Lean build or axiom certification.

Reconciliation with `bb6957099011e07b7776e223e38c2c3403485c2c` preserves the subsequent eight Open retirements and the peer Open-to-Conditional evidence update. The collar-parameter retirement gives the historical checkpoint **770 active nodes, 615 Proved, 145 Open and 10 Conditional**. Positive-energy nonstationarity was among the eight parallel retirements, so this simplification adds only the remaining parameter-limit consequence.

The final integration also preserves [PR #182](https://github.com/gexahedron/unit-vector-flows-lean/pull/182) from main `7dc2df90075fd297673899d85bc28714c3cb6067`, whose accepted moving-track label proof gives **770 active nodes, 616 Proved, 144 Open and 10 Conditional**. The [accounting](README.md#accounting) separates the 28 unfinished obligations removed by mathematical simplification from this one additional accepted-proof credit, for 29 fewer unfinished obligations overall. The numerical Open decrease is 25; the one Open-to-Conditional status transfer receives no completion or simplification credit. These changes add no external-dependency savings to this source-level review.

The main simplification uses the original class fibres and tagged native boundary configurations directly. Its geometric inputs remain unfinished where the blueprint says Open. In particular, **`strip-gluing` remains Open for the actual class-preserving boundary/count correspondence, with multiplicities**. Neither an abstract parity theorem nor a collar-to-polygon transport automatically supplies that entire correspondence.

| Obligation already retired in the merged change | Existing compatible construction | Exact reason |
| --- | --- | --- |
| `ordinary-low-dimensional-compactification--boundary-topology` | `FaceCollars.exists_compactification` | The chosen construction supplies the half-line atlas, compactness, Hausdorffness, original open dense interior, exact tagged boundary and designated convergence identity together. |
| `ordinary-low-dimensional-compactification--boundary-parity` | `PSS.boundaryEven_of_compactification` | Apply the existing theorem to the actual compactified class fibres; no all-arity or arbitrary-building acceptance is needed. |
| `strip-gluing--disc-end-acceptance` | `ClassFibreCollar.ofStrip` and its literal readbacks | Any supplied same-class nonstationary native open strip collar has the required class-fibre transport. Its directory name does not restrict its type to broken strips. |

## 1. Assemble the topology from designated limits

Source: [Unconditional/Gluing/CollarAssembly.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/Gluing/CollarAssembly.lean), `FaceCollars.exists_compactification`.

Fix the original full endpoints and integral class B. Let I_B be the original one-dimensional native quotient and let F_B be the finite tagged carrier of actual broken pairs and marked Maslov-two discs in that class. Retain the supplied punctured collar at every tagged face. The theorem requires:

- the original interior to be Lindelof and locally openly embedded in the real line;
- geometric convergence to a designated interior point to agree with convergence in the original interior topology;
- convergence to a designated face to be equivalent, for arbitrary original interior sequences, to eventual membership in every tail of that same collar;
- uniqueness among designated interior and face limits;
- a strictly increasing subsequence with a designated limit for every original interior sequence.

The result is a topology on the literal type I_B disjoint-union F_B, with a half-line atlas, compactness, Hausdorffness, first countability, the original interior as an open dense subspace, and boundary exactly F_B. Its sequential convergence agrees with the supplied relation to designated points. The atlas and topology are constructed together. Smooth chart transitions and additional Sobolev norm comparisons are not hypotheses of this theorem.

The compactification action remains Open for its genuine geometric inputs. The transitive prerequisite closure checked at the pinned review revision contains all ten former direct children of `face-list--disc-limits`: ordinary bubble control, critical shape, the designated disc-face buildings, native geometry, the proper-stage and critical marked nodes, energy conservation, class conservation, the critical disc witness and its area. Selected profiles, physical maps, marked discs, nodes, gauges, full chords and original classes are retained.

## 2. Count the boundary in the original integral class

Source: [PSSClassCounts.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/PSSClassCounts.lean), `BoundaryCompactification`, `boundaryEven_of_compactification` and `classCount_zero_of_boundaryEven`.

`BoundaryCompactification Interior label` asks, for each class C, for a compact Hausdorff half-line manifold on `Interior C` disjoint-union the fibre `{a // label a = C}`. It requires the supplied interior topology to embed openly and densely, and its boundary to be exactly that tagged fibre. These are direct projections of the preceding collar-assembly result.

`boundaryEven_of_compactification` rewrites the cardinality of the tagged fibre as the cardinality of the boundary, using the injective `Sum.inr`, and applies `ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one`. `classCount_zero_of_boundaryEven` then gives the zero class-refined boundary count over `ZMod 2`. The weights and original coefficient homomorphism are applied to that same count.

The actual consumers remain `pair-square--curved-identity` and `pair-square--local-height-curvature`, with their original boundary-weight and disc-weight identities. The route does not assume an all-arity `BubbleInclusiveGluing`, a bubble-free polygon theorem, or the stronger native Sobolev acceptance bundle. The tagged face carrier is not quotiented by its full-building image, and no multiplicity is discarded.

## 3. Transport the same disc collar with the existing constructor

Source: [Unconditional/BrokenEndAcceptance/FibreCollar.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean), `ClassFibreCollar.ofStrip`.

Its inputs are the native geometry's exact marked-strip data, the chosen unary domain, closedness of the two boundary labels, a positive radius epsilon, the original nonstationary strip curve w on `(0, epsilon)`, an open embedding of its translation-quotient curve in the **full original quotient**, and the equality of its labelled class with B at every parameter.

Its radius and strip curve are literally epsilon and w. Its native configuration is the same strip filled at the supplied mark. `ofStrip_strip` and `ofStrip_native` are reflexivity proofs; `passage` proves the exact round trip through `unaryConfigurationModuliHomeomorph`; `native_map` identifies the literal recovered map; `moduliClass_chart` retains B. `acceptancePrefix` supplies the positive interval, open image, homeomorphism and representative configurations.

The retained Open `collar-coverage--disc-collar` must supply this actual native open embedding. The separate continuity, injectivity and local-fullness obligations remain active. This review does not replace them by a weaker statement of openness only inside an index stratum, nor does it claim a new compiled adapter from scalar-interval local fullness.

The class input is the unchanged `collar-coverage--disc-class-addition` on the same restricted corrected family. Existing bridges are:

- [NativeRetainedUnaryGeometry/Stage.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/NativeRetainedUnaryGeometry/Stage.lean), `class_transport`: the original strip polygon class mapped by `mixedStagePairClassMap` equals `stripClassWithLabels`;
- [NativeRetainedUnaryGeometry/Trine.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/NativeRetainedUnaryGeometry/Trine.lean), `class_transport`: equality with the same original full class;
- [MixedStageDiscClassDifference.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Pairwise/MixedStageDiscClassDifference.lean), `mixedStagePairClassMap_disc_lower` and `_upper`;
- `stationaryBubbleClass`, the boundary-labelled disc class with zero stationary-strip contribution;
- [DiscFaceBuildings/Main.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/DiscFaceBuildings/Main.lean), supplying the same designated face building and its class/realization.

No new recovery map, class carrier, parameter threshold, norm or face enumeration is chosen. Correction, class addition, local openness, endpoint convergence, coverage and the final labelled count identification retain their genuine unfinished work.

## 4. Why arbitrary-building exhaustion is excluded

Source: [Unconditional/DiscLimits/Rerooting.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/b8a70fa9593ce6608692b0c32701b776537c02a9/JainFirst/Unconditional/DiscLimits/Rerooting.lean), `fullConverges_rerootedFaceBuilding`, `rerootedFaceBuilding_ne` and `not_compactificationFibreAcceptance`.

A sequence that FullConverges to a designated stationary-disc face also FullConverges to its rerooting. The two are different points of the current FullBuilding quotient: the designated root has the original chord ends, whereas the rerooted disc root has none. Therefore arbitrary-building exhaustion by the published main-rooted face assignment is false once such a face is realized. The corresponding stronger `CompactificationFibreAcceptance` is not a suitable target for this route.

This corrects the earlier review's advice to preserve arbitrary-building exhaustion and retire the whole `strip-gluing` action. The merged route instead removes that false, unnecessary assertion, retains designated-limit extraction and uniqueness, and keeps `strip-gluing` Open for the actual tagged count identification. It changes neither FullConverges nor the genuine geometric representatives.

The revised paper is compatible with this route: it adjoins the actual counted broken-strip and marked-disc ends and uses the full topological boundary of that chosen compactification. It does not identify every possible FullConverges building with a boundary point. No additional paper change is needed for this correction.

## 5. Pinned external candidates and adapter costs

The earlier `docs/research/v2-simplification-308c` external audit was used as the starting point. The following refresh finds no additional justified reduction in active obligations from adopting another dependency. The audit compared actual theorem types and hypotheses, target domains and boundary conditions, original carrier/class transport, toolchains and available licensing information. It did not infer suitability from a repository or theorem name. No external source was copied into the project.

### Tau Ceti nonlinear exchange gluing

[TauCetiProject/TauCeti at 68f7ef591a2a4e77f976ddc6b39319a85c739530](https://github.com/TauCetiProject/TauCeti/blob/68f7ef591a2a4e77f976ddc6b39319a85c739530/TauCeti/Geometry/Symplectic/Floer/PairOfPants/Exchange/Pregluing/Gluing.lean), `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_exchange`.

The theorem constructs a nearby exact Floer solution on the pair of pants in a symplectic vector-space target, from a uniformly bounded family of right inverses on the cylindrical weighted Sobolev spaces. Its right-inverse hypothesis already contains `D.comp Q = id` and a uniform bound. The conclusion supplies a solution and exponential pointwise closeness, not injectivity of the neck parameter, native quotient openness, coverage, or the boundary collar's convergence identity.

Potential active targets were native disc corrections, disc collar injectivity, local fullness and endpoint acceptance. The domain, totally-real boundary conditions, moving native weighted spaces and actual class/quotient identifications would all require additional adapters. The central analytic inverse input is assumed. The source uses Lean 4.37.0-rc1 and mathlib `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`, while the project baseline uses Lean 4.36. No dependency upgrade is justified for this task. Net additional retirement: zero.

### Tau Ceti capped-end linear gluing

[Commit 70eb0051b4746a9a78e590cef1fc9d0e1f46a73f](https://github.com/TauCetiProject/TauCeti/commit/70eb0051b4746a9a78e590cef1fc9d0e1f46a73f) introduces `exists_forall_ge_exists_rightInverse_jetOperator_cappedEndGluing` and `exists_forall_ge_isFredholm_and_index_jetOperator_cappedEndGluing_eq` for a cylinder glued into the capped surface `ℂ ∖ {1}`.

These are conditional linear gluing statements on that domain. They require the component inverses and coefficient comparisons. They do not provide the native minimal-disc boundary surgery or the retained corrected-strip class/index identity, and they do not supply a nonlinear native collar. Net additional retirement: zero.

### Tau Ceti sphere attachment and flat-boundary estimates

[Commit 46d3ff51bcba18bf03dfb45c7ff4b3553ba6e611](https://github.com/TauCetiProject/TauCeti/commit/46d3ff51bcba18bf03dfb45c7ff4b3553ba6e611) supplies sphere-attachment comparisons through annular neck estimates, including `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer`. Its domains contain full annuli in open source sets; the conclusion identifies a sphere-bubble attachment under vanishing inner and outer energy assumptions. It does not supply a Lagrangian half-neck, a marked boundary disc, or native integral-class preservation.

[Commit bd739390a84cdf6e2c13632fef9c760c9bb82c08](https://github.com/TauCetiProject/TauCeti/blob/bd739390a84cdf6e2c13632fef9c760c9bb82c08/TauCeti/Analysis/PDE/Regularity/FlatBoundary/HigherOrderEstimate.lean) addresses second-order divergence-form Dirichlet regularity with `H1_0` data and controlled coefficients. Its boundary problem differs from the native first-order totally-real trace problem and moving weighted degeneration. These sources do not discharge the retained boundary rescaling, node, source-class or collar actions. Net additional retirement: zero.

### Atlas one-manifold classification

[Deicyde/atlas-lean at bbef716f89863df0205ca6a4cbb8512e5c894d09](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/MathlibExt/Geometry/Manifold/OneDimensional.lean), `compact_connected_one_manifold_with_boundary_classification`, classifies a compact connected smooth one-manifold with boundary as a circle or a closed interval.

It assumes smooth-manifold, Hausdorff, compact, connected and second-countable data. The existing topological boundary-parity theorem already gives exactly the desired result with fewer requirements and is in the pinned dependency path. Importing the classification would add smoothness/connected-component transport work with no removed active input. The inspected snapshot targets Lean/mathlib 4.35. Its LICENSE contains an additional notice before the Apache text; no code was copied. Net additional retirement: zero.

### DeepMind formal papers

[google-deepmind/formal-papers at 4573418837ba257bb7b870b5536c64527b803642](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642) was checked against the earlier audit. The later changes found were documentation, annotations and CI. The unit-vector-flow entry states the conjecture and uses an explicit conjecture hypothesis; it does not prove the universal flow theorem. Existing interior annular estimates do not construct the required native boundary collars. Net additional retirement: zero.

## Review outcome

The compatible savings come from direct use of already checked project and pinned-library theorems while retaining their exact geometric inputs. The three retirements discussed above are already included in the merged fourteen-obligation reduction. Of the two separately reviewed consequences, positive-energy nonstationarity was subsequently retired by the parallel simplification on main; the final patch retires only the quantitative collar-parameter consequence. Both are applications of existing project results, not external-dependency savings. The nonstationarity overlap is counted once.

No new dependency upgrade is recommended. The current compactification still owes designated extraction and the same-collar convergence hypotheses, and the current `strip-gluing` still owes the actual class/multiplicity correspondence. No false arbitrary-building acceptance or unchecked physical gap is treated as completed.
