# Exact collar/parity reuse and external formalization audit

Date: 10 December 2026. Reviewer: external-reuse subtask 2653.

## Scope and accounting

The immutable project baseline is `717b24503cb7d36351ad7780c12c8680666de581`. Its active `blueprint/milestones.json` contains 791 nodes: 608 Proved, 169 Open and 14 Conditional. The larger atomic catalogue contains historical obligations and is not the active count.

This review supports retirement of exactly three currently Open derived obligations by direct use of existing generic theorems. It does not claim that their geometric inputs are proved. The compactification, disc-collar construction, full convergence, coverage, class identity and common-selection obligations remain on the active path. This report does not itself mutate the active graph.

| Active obligation | Existing construction | Why a separate Open action is redundant |
| --- | --- | --- |
| `ordinary-low-dimensional-compactification--boundary-topology` | `FaceCollars.exists_compactification` | The chosen compactification theorem simultaneously supplies its half-line atlas, original interior embedding, compactness, Hausdorffness, exact boundary and convergence identity. |
| `ordinary-low-dimensional-compactification--boundary-parity` | `ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one`, with the existing cardinality rewrite in `stableBoundaryParity_of_gluing` | Apply boundary parity separately to each exact compactified class fibre. No new geometric assumption or all-arity compactification is necessary. |
| `strip-gluing--disc-end-acceptance` | `ClassFibreCollar.ofStrip`, its `passage`, `native_map`, `moduliClass_chart` and `acceptancePrefix` projections | The constructor is generic in any same-class nonstationary strip curve. Its broken-end directory does not restrict its type to broken ends. The already required disc collar and class identity give its exact inputs. |

## 1. The compactification already supplies the boundary topology

Source: [Unconditional/Gluing/CollarAssembly.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Unconditional/Gluing/CollarAssembly.lean), `FaceCollars.exists_compactification`.

For an interior type `I`, a finite face type `F`, their actual punctured collars `κ`, and a fixed relation `conv`, this theorem takes:

- local real-coordinate neighbourhoods of the original interior and its Lindelöf property;
- the interior identity `conv seq (inl v) ↔ Tendsto seq atTop (nhds v)`;
- the face identity equating `conv` with eventual entry into every tail of the same collar;
- uniqueness of those limits and extracted convergent subsequences.

It returns one topology on the literal type `I ⊕ F`, together with `ChartedSpace (EuclideanHalfSpace 1)`, `CompactSpace`, `T2Space`, `FirstCountableTopology`, the open dense original `Sum.inl`, boundary exactly `range Sum.inr`, and sequential convergence equivalent to the supplied `conv`. Its proof uses `κ.topology` and `κ.exists_chartedSpace`, so these conclusions refer to the same constructed topology. There is no separate smooth transition-map assumption.

The exact project acceptance, [NativeInterface/V2/Boundary.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/NativeInterface/V2/Boundary.lean), `CompactificationFibreAcceptance`, includes precisely these clauses for each relative integral class. It additionally retains full-building realization, assignment injectivity, boundary exhaustion, class preservation, face realization and interior realization.

Retirement is sound only when the retained compactification endpoint is explicitly this same fibre acceptance, with the original full-building assignment and `FullConverges` relation. The boundary-topology node's existing evidence already selects this `FaceCollars` route. Retiring the node removes a duplicate projection of the chosen theorem, not an independent unfinished atlas construction.

## 2. Boundary parity is a direct fibrewise application

Source: [Floer/V2/Bubbling.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Floer/V2/Bubbling.lean), `stableBoundaryParity_of_gluing`.

Fix the actual unary endpoints and the original relative class `B`. Let `F_B` be the subtype of actual stable ends with `stableEndClass = B`, and `C_B := OneDimensionalPolygons B ⊕ F_B`. The compactification already supplies the half-line charts, compactness, Hausdorffness, and `hb : boundary C_B = range (Sum.inr : F_B → C_B)`.

The existing proof performs exactly this cardinality rewrite before applying the existing boundary theorem:

```lean
rw [Nat.card_congr (Equiv.ofInjective (Sum.inr : F_B → C_B)
  Sum.inr_injective), Nat.card_coe_set_eq, ← hb]
exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one
```

This is a transcription of the already present proof, with its fixed face and compactification types abbreviated; it is not a new compiled declaration or a new axiom audit. The generic theorem is applied to `C_B` itself. Its boundary is the full class fibre including both positive broken strips and stationary-disc faces. The relative class, full carrier and multiplicities are unchanged.

Do not invoke the bundled `stableBoundaryParity_of_gluing` by assuming an all-arity `BubbleInclusiveGluing`: that helper quantifies over every positive arity, whereas the retained proof only needs unary fibres. Its displayed proof uses only the chosen fibre, and the underlying generic boundary theorem applies directly there. Equally, a bubble-free polygon theorem cannot replace this full stable-boundary argument.

The actual consumers are `pair-square--curved-identity` and `pair-square--local-height-curvature`. They should use the existing boundary parity theorem on the retained exact compactification and keep their original boundary-weight and disc-weight identities. No new Conditional parity action is required.

## 3. Disc-end transport uses the existing generic collar constructor

Source: [Unconditional/BrokenEndAcceptance/FibreCollar.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Unconditional/BrokenEndAcceptance/FibreCollar.lean), `ClassFibreCollar.ofStrip`.

Its inputs are the native geometry's exact marked-strip data, the chosen unary domain `d`, closedness of the two boundary labels, a positive radius `ε`, and:

```lean
w : Ioo (0 : ℝ) ε →
  {v : Strip (D.pairData a b) input output // v.Nonstationary}
hw : IsOpenEmbedding (fun t ↦ stripPoint _ input output (w t))
hB : ∀ t, stripClassWithLabels D a b (w t).val = B
```

Its output is a `ClassFibreCollar ... B` whose radius and strip curve are literally `ε` and `w`. The native configuration is `unaryConfigurationOfStrip ... (w t)` using the supplied mark. Its image is open in `OneDimensionalPolygons` of the same class. `ofStrip_strip` and `ofStrip_native` are reflexivity proofs; `passage` proves the exact round trip through `unaryConfigurationModuliHomeomorph`; `native_map` identifies the literal recovered map. `acceptancePrefix` supplies the positive interval, open image, homeomorphism and representative configurations.

The original `collar-coverage--disc-collar` provides the actual corrected curve and its native quotient collar. The type match is strict: the constructor asks for openness in the full original translation quotient, not just an index-two subset. The retained `collar-coverage--disc-local-fullness` explicitly requires neighbourhoods in that original quotient and therefore supplies exactly this property. It remains Open.

The class input is the unchanged `collar-coverage--disc-class-addition` on the same restricted corrected family, with `B = stationaryBubbleClass f`. Existing bridges are:

- [NativeRetainedUnaryGeometry/Stage.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Unconditional/NativeRetainedUnaryGeometry/Stage.lean), `class_transport`: the original strip polygon class mapped by `mixedStagePairClassMap` equals `stripClassWithLabels`;
- [NativeRetainedUnaryGeometry/Trine.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Unconditional/NativeRetainedUnaryGeometry/Trine.lean), `class_transport`: equality with the same original full class;
- [MixedStageDiscClassDifference.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Pairwise/MixedStageDiscClassDifference.lean), `mixedStagePairClassMap_disc_lower` and `_upper`;
- `stationaryBubbleClass` itself is the boundary-labelled disc class, with zero stationary-strip contribution;
- [DiscFaceBuildings/Main.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/717b24503cb7d36351ad7780c12c8680666de581/JainFirst/Unconditional/DiscFaceBuildings/Main.lean) supplies the same designated face building and its class/realization.

No new strip map, class carrier, parameter threshold, norm, or face enumeration is selected. This constructor does not prove disc correction, nonstationarity, class addition, local openness, endpoint convergence or coverage; those exact physical inputs remain required.

## 4. Preservation conditions for the wider graph migration

If `face-list` and `strip-gluing` are also retired as aggregate wrappers, preserve their actual geometric inputs directly at the exact compactification endpoint: `face-list--breaking-limits`, `face-list--disc-limits`, `face-list--face-building-injectivity`, and `strip-gluing--broken-end-acceptance`, as well as the existing disc-collar and class-addition inputs. In particular, uniqueness among designated compactification points does not imply exhaustion of an arbitrary `FullConverges` limit.

The full-building assignment must keep class equality, `FaceRealization`, `InteriorRealization`, assignment injectivity, arbitrary-limit exhaustion and the literal convergence identity. There must be no circular dependence on the curved square identity.

## 5. External repositories: exact candidates and adapter costs

The earlier `docs/research/v2-simplification-308c` external audit was used as the starting point. The following refresh finds no additional net reduction in active obligations from adopting another dependency. This is a source/type compatibility audit, not a new build or axiom certification of external repositories.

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

The useful reduction comes from using the project's already compatible generic collar and boundary theorems directly, thereby removing three separate derived Open actions while retaining their actual unfinished geometric inputs. No external dependency replacement or upgrade is counted as a saving. No unchecked physical gap is retired by this review.
