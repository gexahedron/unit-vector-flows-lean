# External reuse audit for Jain proof simplification

This report reconstructs the completed read-only source/type audit after the execution environment reset. The original review inspected project main `188fe6093c418124f56034e20da6e59f71b024e6`, the pinned TauCeti revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, and actual external declaration bodies through the GitHub connector. It is not a compilation audit of imported repositories, and it does not assert completion of any interrupted postintegration check.

## Findings

The audit found no new external-library import that discharges the remaining H moving-boundary gluing or native compactification geometry without proving substantial existing obligations in adapters. The best low-cost reuse is already available in the pinned dependencies and local source:

1. The existing generic moving-source Newton continuity theorem removes a separate correction-family argument and removes the unnecessary derivative-in-neck continuity demand. This is audited separately in `independent-newton-review.md`.
2. The existing local feature-jet machinery can construct exact source gauges once the actual retained frame/trace inputs are supplied.
3. A later exact application, recorded in the homotopy-boundary-atlas review, uses the already-pinned TauCeti local half-space atlas assembler to retire the separate H boundary-atlas action. This positive finding supplements the earlier external survey; it requires no new library or toolchain upgrade.

## 1. Successful already-pinned reuse: the homotopy boundary atlas

The exact theorem is `TauCeti.exists_chartedSpace_euclideanHalfSpace_one_boundary_eq` in [pinned Boundary/OneDimensional.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean).

It constructs a `ChartedSpace (EuclideanHalfSpace 1) Z` on an already supplied topological space, with boundary equal to a specified arbitrary subset B. Its inputs are half-interval neighbourhood models at points of B and real neighbourhood models elsewhere. It does not construct or replace the topology, require that B already be finite, or require smoothness of the atlas.

For the homotopy proof, retain the original metrizable convergence space Z. The identity points are ordinary native points `(0,u)`, not a newly assumed finite tagged carrier. Composition and end-breaking tags form the already retained finite added-face carrier. The unbroken locus is open because that finite added-face set is closed in the Hausdorff space. The native regular zero-set charts provide real models at positive-parameter interior points. The existing same-section implicit-function theorem supplies identity half-interval models. At each added face, the retained recovery embedding plus the still-Open full native coverage supplies a half-interval neighbourhood; an embedding alone does not supply coverage. Remove the finitely many other added tags when choosing the neighbourhood.

The theorem now assembles exactly the desired topological atlas on the SAME Z. Compactness remains the existing extraction/conservation/classification deduction. Boundary finiteness follows afterward; no separate identity-count premise is hidden. This justifies retirement of `continuation-homotopies--parameter-boundary-topology` as a direct use of formalized generic mathematics. All actual native charts, coverage, convergence-topology and extraction producers remain.

This finding refines the earlier negative assessment: no newly imported global classification theorem is needed, but a precise already-pinned local assembly theorem is useful.

## 2. Existing feature-jet source gauges

`JainFirst.Unconditional.ContinuationEquationContinuity.sourceGaugeFromFeatureJets` in [FramesProjectionProfiles.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationEquationContinuity/FramesProjectionProfiles.lean) is generic in a topological parameter A, finite-dimensional feature space X, and complete normed fibre E. It accepts smooth feature maps `f : A -> C(Square, X)` with values in a common compact carrier, a uniform first-strip-derivative bound, uniform convergence of feature first jets as the parameter varies, and smooth idempotent projectors whose fixed spaces are exactly the retained boundary planes. It returns `ContinuousWeightedSourceGaugeFamily P a0`.

The result preserves the original boundary-plane assignment and gives an open parameter neighbourhood, actual weighted source isomorphisms, identity at the base parameter, and all six coefficient fields continuous in the bounded-function norm: forward/inverse matrices and their longitudinal/transverse first derivatives.

The underlying declaration `JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge.projectionContinuousWeightedSourceGaugeFamily` in [TrineSpatialGluingGaugeFamilyContinuous.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Pairwise/TrineSpatialGluingGaugeFamilyContinuous.lean) requires no separate parameter-uniform bound assumption; local boundedness and smallness come from continuity of the projector profiles.

`ContinuationEquationContinuity.nonempty_sourceGauge_ofMovingTrace` in [MovingSourceGauge.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationEquationContinuity/MovingSourceGauge.lean) constructs those exact projectors from pulled-back fixed-brane trace geometry. Inputs include `MovingTraceFamily`, actual frame-feature identities, compact feature support, and uniform feature-jet convergence.

The source-identification action can be a corollary only if the H frame construction already supplies these exact inputs. The current H prose contract does not explicitly identify the compact actual feature carrier and pulled-back fixed-brane trace data. Adding an unproved independent hypothesis would not justify a retirement. End-breaking additionally needs the moving sigma boundary geometry trivialized. No H source-identification retirement was credited by this audit.

Stronger wrappers `negativeMoving_nativeC1_of_uniformJets` and `positiveMoving_nativeC1_of_uniformJets` in [MovingEquationContinuity.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/Unconditional/ContinuationEquationContinuity/MovingEquationContinuity.lean) return source gauges and the full local native/C1 equation certificate from genuine moving frames, exact traces, and first-jet convergence. Their concrete domain is the existing negative/positive continuation-breaking family. H still requires an actual identification or generalization of the shared construction.

## 3. TauCeti family inverse theorem: already pinned, premises include the missing geometry

Pinned [InverseFunctionTheorem/Family.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Calculus/InverseFunctionTheorem/Family.lean), blob `5604e53f138082ca62a6f5f149e52383d8f69701`, exports `TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`.

Inputs are maps `Phi : i -> E -> F` and `Phi0 : E -> F` between fixed Banach spaces; eventual C^n regularity on a fixed open set; `TendstoContDiffAt` convergence there; and an invertible derivative at the base point. It gives local inverse homeomorphisms on a common source, a common target neighbourhood, and C^n convergence of inverses. This can replace a generic family-inverse argument. It does not construct H source gauges or equation continuity: those are what make its fixed-domain and convergence hypotheses true.

Current-main [InverseFunctionTheorem/Parametric.lean](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Calculus/InverseFunctionTheorem/Parametric.lean), blob `3198d40cc72c79e46d7a3ac52fb6bd9d663a6010`, exports `ContDiffOn.parametric_invFunOn`. It assumes a jointly C^n map on an open subset of P x E, injective slices, and invertible slice derivatives. This file is absent at the pinned revision and likewise supplies no moving source trivialization.

The project and pinned TauCeti use Lean 4.36.0. Current TauCeti main, when inspected, uses 4.37.0-rc1. Upgrading for the newer theorem would add compatibility work without closing the geometric gap. Moreover, the selected C0 Newton route does not need such a differentiable inverse-family theorem at all.

## 4. TauCeti Floer gluing: different domains, no local fullness

[Pregluing/DomainDependent/Gluing.lean](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Geometry/Symplectic/Floer/Pregluing/DomainDependent/Gluing.lean), blob `ea1d449ae805dfc5ae120b8d5833183f6459d28e`, contains actual results including `TauCeti.SymplecticForm.exists_eventually_exists_floerOperator_eq_zero_preglue_of_eventually_eq` and related correction theorems.

Their domain is a periodic cylinder with vector-space target, using `CylinderSobolev.W1p V p` and `Lp V p stripMeasure`. They require transverse periodicity, bounded component right inverses, and global coefficient bounds. The domain-dependent family must eventually equal the specified translated component data. The file explicitly excludes local surjectivity of the gluing map and transfer to a closed symplectic manifold.

H adapters would have to supply Lagrangian boundary trace domains instead of periodic Sobolev domains; original weighted source/target identifications; curved-target nonlinear readback; relative perturbation terms that decay but are not literal component equations; native uniqueness/local fullness; and compactification topology. These are substantive parts of the present open work, not inexpensive syntactic adapters.

## 5. Boundary parity and classification repositories

The project [EvaluationCobordism.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/188fe609/JainFirst/EvaluationCobordism.lean) already uses `ModelWithCorners.finite_boundary_euclideanHalfSpace_one` and `ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one` from pinned [Boundary/OneDimensional.lean](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean).

Its `finite_modTwo_card_eq_of_boundary_equiv` needs a compact Hausdorff space with `ChartedSpace (EuclideanHalfSpace 1) C` and a boundary equivalence. No smooth manifold-with-boundary structure is required. An external smooth classification theorem asks for more infrastructure than the present counting argument needs.

| Repository | Exact result inspected | Version and adapter assessment |
|---|---|---|
| [Deicyde/atlas-lean](https://github.com/Deicyde/atlas-lean/blob/wiki/autoform-blueprint/MathlibExt/Geometry/Manifold/OneDimensional.lean) | `compact_connected_one_manifold_with_boundary_classification`; smooth equivalence to circle or interval | Default branch `wiki/autoform-blueprint`, Lean 4.35.0. Requires a smooth half-space atlas, connectedness, compactness, Hausdorffness, second countability. Would reintroduce smooth-boundary work avoided by the topological route. File blob `a76fe2bd4d4420469aec12cd5075d0003099b00b`. |
| [stevensivek/1-Manifolds](https://github.com/stevensivek/1-Manifolds/blob/master/OneManifold/Main.lean) | `real_or_circle_homeomorph_of_one_manifold`; compact circle classification | Lean 4.30.0-rc1. Genuine topological classification. Could help proper-ray, but requires roughly 13-file port, a locally-real to chart adapter, and countability work. Compact path arcs are now proved locally. Main blob `744bf381b98204a05edd652232278622c3ca38fc`. |
| [t4v1/damian_formalizare](https://github.com/t4v1/damian_formalizare/blob/main/MorseFloer/Part1/OneManifold.lean) | `MorseFloer.OneManifold.circle_of_locallyArc` and compact boundaryless classification | Lean 4.34.1. Does not construct the required boundary compactification. OneManifold blob `8c447d7ed404554fa2d2708c02c0e5d7a79f9c07`. |

Exact toolchain files were read; versions are not inferred from repository descriptions. The project mathlib pin is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## 6. Other compactification abstractions are models, not native identifications

`TauCeti.separationCornerChart` in [Compactification/SeparationMatrix/CornerChart.lean](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Topology/Compactification/SeparationMatrix/CornerChart.lean) is a genuine homeomorphism `ker (x -> x o c) x (Fin k -> R>=0) ≃t separationCornerSet b` for the compactification of finite time-shift families modulo common translation. Gluing coordinates are rho = exp(-T).

It applies to exactly solvable Morse trajectories parameterized by time shifts. Identifying native Floer moduli with this model requires gluing uniqueness, fullness and compact-convergence comparisons. Thus it does not remove those obligations.

The [TauCeti Floer roadmap audit](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/DGFloer/README.md) records real formalized flat elliptic analysis, energy/end estimates, and Morse/Floer algebra in `damian_formalizare`. It explicitly records that trajectory spaces and broken-trajectory counts enter as hypotheses in the abstract algebra. Those results do not furnish native Lagrangian compactification or chain-map compactification here.

PaperLib [ManifoldNeck.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean) and [NeckAnalysis.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/SymplecticFloer/NeckAnalysis.lean) contain actual annular energy/oscillation and puncture-extension results. Their domains are interior annuli/spheres, not retained moving Lagrangian boundaries. The [PaperLib README](https://github.com/google-deepmind/formal-papers/blob/main/README.md) explains that `@[megatheorem]` declarations introduce private axioms and propagate dependency tags; a superficially suitable import must be checked for this before counting it as a proved replacement.

## Accounting limit

The successful atlas application uses already-pinned generic mathematics and the unchanged actual geometry producers. No fresh external import is credited. The other external repositories above were checked for precise hypotheses, domain mismatches and toolchain costs; none supplies a cheaper replacement for the remaining original H boundary/source constructions. This is a completed source-review finding, not a claim that any actual H producer has passed a new Lean acceptance gate.
