> **Historical first-pass review, superseded in part by round 2.** The universal-coefficient / fixed F₂(t) route is not adopted. The selected route retains the already-formalized generic field and its incident involutions. References to full stage homology, chain complexes, or a full square identity are replaced where specified in [round2-report.md](round2-report.md). The external-source and mathematical investigations below are preserved as research history, not current acceptance or workload claims.

# External formalization reuse review

Audit date: 9 December 2026. Target source: `gexahedron/unit-vector-flows-lean` at `3367d65f2473ad7ed8255f26ec801dfd400715b0`. This is a source and theorem-contract audit, not a fresh compiler or recursive-axiom certification of an external repository. No dependency or Lean source was changed for this review.

## Findings that change the implementation plan

The useful coefficient simplification is already supported by the target repository's actual Lean algebra. Work universally over

\[
 R=\mathbf F_2[X,Y,1/(XY(X+Y))],\qquad
 \sigma(X)=X,\quad \sigma(Y)=X+Y.
\]

Establish the four-generator calculation once over this integral domain, then specialize the same finite carrier and its integer exponents to any nonzero conserved triple. This removes the need to extend a vertex permutation to an automorphism of the graph's entire coefficient field. It also permits the graph circulation to be encoded in one rational-function variable. Both changes have substantial existing formal support; they are not prospective benefits from a new external library.

No inspected external library supplies the missing geometric count producer with the target's actual strip equation, fixed selected datum, full finite carriers, boundary conditions, weighted completions and native class readback. The strongest apparent shortcut, a repository advertising Floer invariance, takes the decisive broken-trajectory and homotopy count identities as hypotheses. Importing it would rename the remaining geometry and add adapters.

The target already imports the useful compact one-manifold boundary parity theorem from TauCeti and has selectively ported two PaperLib analytic/algebraic lemmas. That targeted approach is preferable to a new broad dependency.

## 1. Existing algebra that supports the new proof

### Universal vertex coefficients

The following files are present in the pinned target source, rather than newly proposed formalization:

* [UniversalTrineCoefficients.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/UniversalTrineCoefficients.lean)
* [UniversalVertexCounts.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/UniversalVertexCounts.lean)
* [SemilinearVertexCancellation.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Pairwise/SemilinearVertexCancellation.lean)
* [PolynomialCirculation.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/PolynomialCirculation.lean)

`UniversalTrineCoefficients.Poly` is `MvPolynomial (Fin 2) (ZMod 2)`; `Coeff` is `Localization.Away` the product `X 0 * X 1 * (X 0 + X 1)`. It proves that the denominator is nonzero, the localization is an integral domain, the polynomial algebra map is injective, and the localization has characteristic two. Its `polynomialSwapEquiv` fixes `X 0` and sends `X 1` to `X 0 + X 1`. Preservation of the denominator gives the localization automorphism `swap` via `IsLocalization.ringEquivOfRingEquiv`. The file proves involutivity and the action on the three named units.

For any commutative characteristic-two ring and units `f : Fin 3 → Kˣ` with `f 0 + f 1 + f 2 = 0`, `specialize f hf : Coeff →+* K` exists. Its construction uses `IsLocalization.Away.lift`; the denominator maps to a unit. `specialize_trine` and `specialize_unique` give the required evaluations. A field hypothesis is not needed for this specialization.

`UniversalVertexCounts` transports a product of integer powers of units and then a finite sum. Its `universalMatrix V` uses the very same `V.Strip x y` and exponent function as the existing `VertexStrips` matrix. `specialize_universalMatrix` is entrywise equality to `V.count`, and `count_zero_of_universalMatrix_zero` transfers vanishing. `count_zero_of_universal_symmetry` packages the actual remaining matrix hypotheses: its shape, square-zero identity and semilinear diagonal gauge over the universal ring. `SemilinearVertexCancellation` proves the cancellation implication over `[CommRing R] [IsDomain R]`, using injectivity and lack of zero divisors, not field division.

**Remaining adapter:** the native geometric square, shape and gauge have to be attached to these same finite carriers and exponents. The existing conditional matrix theorem does not prove those geometric facts. The reduction removes global coefficient-field symmetry engineering; it does not remove compactification, disc potential or geometric symmetry arguments.

### Avoid generalizing all geometry from fields to rings

Several native APIs still use `[Field K]`, including completed character readers. There is no reason to port an entire Floer package to arbitrary rings solely for this argument. Let `F = FractionRing Coeff`, map the same finite matrix `D_R` into `F`, use the existing field-valued statements there, and descend the resulting entrywise zero identity by injectivity of `R → F`. Only afterward apply `specialize : R →+* K`.

The crucial distinction is that no homomorphism `F → K` is required. Such a homomorphism generally cannot exist for arbitrary specialization: nonzero polynomials that become zero in `K` have been inverted in `F`. Only the finite count matrix, whose entries lie in `R`, is specialized. No theorem about base change of Floer homology, no completed Novikov scalar extension, and no flatness theorem is needed.

The target's pinned mathlib supplies [`IsFractionRing.injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/FractionRing.lean). Entrywise equality and finite-sum/multiplication preservation are enough for the matrix descent. The existing universal localization construction already demonstrates suitability of the pinned localization APIs.

### A single rational-function variable

`PolynomialCirculation.encoded` encodes a finite family `c j e` as `∑ j, monomial j.val (c j e)`. `coeff_encoded` recovers the original coordinate, so `encoded_ne_zero` follows from a nonzero diagonal entry. `sum_encoded_eq_zero` transfers conservation. `rationalEncoded` and `exists_nowhere_zero_rational_encoding` embed this into `RatFunc (ZMod 2)`.

This removes a graph-dependent supply of independent transcendental variables and the burden of realizing every local swap on that global field. The graph-theoretic input is still required: a finite family of circulations/cycles covering the edges with the stated nonzero diagonal entries. The file explicitly supplies the algebraic encoding, not existence of those cycles. A revised proof should connect the already available bridgeless-graph cycle cover to this theorem, rather than claim rational encoding alone proves the graph lemma.

## 2. External candidate comparison

| Source and immutable revision | Compatibility and license | Genuine useful content | Why it does not close the target's remaining geometry |
|---|---|---|---|
| `t4v1/damian_formalizare`, `545ebb1a7d4c55299b1f59787a7ff0d4d703af27` | Lean/mathlib 4.34.1; Apache 2.0 | Elliptic/Fredholm foundations, finite-count homological algebra, boundaryless one-manifold classification | The chain-map and chain-homotopy identities are explicit hypotheses; general Floer gluing is not a constructed theorem. Target uses Lean 4.36 and an established native Sobolev framework. |
| `FormalCommons/symplectic-geometry`, `d8fb4c2591136bdc28fd1bf8c2dbd8753a86b993` | Lean 4.37.0-rc1; mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; TauCeti `1ecb9b509a56896eaedec5eaeb327d43ce3bf9b4`; Apache 2.0 | Symplectic and Lagrangian foundations, Maslov theory, neighborhood theorems | Public tree inspection found no matching monotone pair-Floer/cobordism count package. A compiler/dependency upgrade would not supply the missing native producer. |
| `google-deepmind/formal-papers`, `49b5d41e2a5d1ccbb67c171160a8a5edeb37b275` | Lean 4.36.0; same mathlib commit as target; different TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`; Apache 2.0 | Real open-annulus neck estimates, interior removable singularities, foundational graph unit-flow statements | Boundary half-neck, Hamiltonian perturbation, retained native labels/maps and gluing collars are not supplied by the inspected theorems. Its Jain object is a conjecture proposition, not a proof. |
| Target's existing TauCeti pin `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` | Already used by target | Compact one-manifold boundary parity, Fredholm/manifold infrastructure | Already incorporated. The missing work is constructing the actual moduli manifold/topology and its weighted boundary identification. |

### Audin–Damian formalization: inspect the hypotheses, not the headline

The [README](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/README.md) accurately explains that geometric input which the project cannot yet express enters as an explicit hypothesis. Thus the low `sorry` count is not evidence that the full original geometric theorems are available.

In [Part2/Ch11.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean), `ChainMapPairs` is exactly the equality of the two finite once-broken counts. `transfer_chainMap` takes a proof of `ChainMapPairs`. Likewise `ChainHomotopyPairs` states the difference of the endpoint count matrices equals the two broken sums, and `transfer_homotopy` takes that equality. `IsConcatenation` supplies the count relation for gluing. The gluing sections do not construct the required geometric gluing theorem. Compactness, asymptotics, regularity and broken limits are recorded by predicates, including `HasBrokenLimits` and `IsLocUnifCompact`; the latter concerns local uniform convergence, not the target's complete native extraction topology.

That algebra is correct and potentially useful in a new project with no chain-complex layer. Here `EdgeReplacement.ChainRetract` and the finite matrix endpoint already implement the weaker algebraic conclusion actually needed. Replacing them by the external homology invariance package would require adapters for grading, matrix orientation and coefficients, while retaining the decisive geometric hypotheses. It is not a reduction.

[Part2/Ch10.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch10.lean) treats the Floer–Morse comparison using supplied count equality, Fredholm and index relations. It does not provide a geometric theorem that can replace the local vertex calculation.

[Part2/Ch16.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch16.lean) does contain substantive Banach-space Fredholm results: `fredholmIndex_locally_constant`, `isFredholm_one_add_of_isCompactOperator`, `fredholmIndex_one_add_of_isCompactOperator` and `fredholmIndex_add_compact`. These concern abstract operators and compact perturbations. They do not prove that the target's actual strip operator equals the desired completed operator or establish its uniform neck estimates. The target already has TauCeti-based Fredholm infrastructure, making a selective port worthwhile only for a specifically missing abstract lemma.

[Part1/OneManifold.lean](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part1/OneManifold.lean) proves that a compact connected Hausdorff boundaryless one-manifold is homeomorphic to a circle. The target needs the boundary version and already imports it from TauCeti. This theorem neither constructs the moduli topology nor identifies its boundary.

Static inspection of this repository found the actual remaining `sorry` at `Part2/Ch6.lean:728`; the relevant Chapter 11 implication proofs do not contain a direct `sorry`. No fresh full build or transitive axiom audit was performed. Even perfect kernel acceptance would not eliminate the explicitly supplied geometric premises.

### FormalCommons symplectic geometry

The [public source tree](https://github.com/FormalCommons/symplectic-geometry/tree/d8fb4c2591136bdc28fd1bf8c2dbd8753a86b993) was inspected recursively (3,223 tree entries, complete response). It contains genuine symplectic manifold, Lagrangian neighborhood, linear Maslov and Weinstein theory. Its public instructions prohibit new axioms and `sorry`, but this review did not independently verify every declaration's transitive axiom dependencies.

No file family matching the needed pair-Floer compactification, Lagrangian cobordism chain comparison or weighted strip gluing was located. This is a scoped search result, not a claim that the entire repository is mathematically irrelevant. For a future narrowly named missing lemma, the relevant foundational files can be inspected and ported. At present, changing the target compiler and TauCeti pin would add integration work without removing any identified open native construction. The private atlas mentioned by its README was not used.

### PaperLib: substantive interior analysis, but scope matters

The [project README](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/README.md) documents private-axiom-backed `@[megatheorem]` declarations and transitive `@[megatheorem_corollary]` markers. This does not mean every PaperLib theorem uses them. It does mean absence of a local `sorry` is insufficient for the target's standard-three-axiom policy: each selected declaration needs its own transitive check. The candidate files inspected here contain no direct megatheorem declaration; their full dependency closure was not freshly audited.

[ManifoldNeck.lean](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean) proves `DarbouxAtlas.exists_manifold_neck_oscillation` for a smooth J-holomorphic curve on an **open annulus**, and `DarbouxAtlas.exists_contMDiffOn_extend_puncture` for a finite-energy **interior puncture**. [NeckAnalysis.lean](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/Geometry/SymplecticFloer/NeckAnalysis.lean) proves annular energy decay, annular oscillation control and positive sphere energy. These are credible analytic ingredients, not just theorem-shaped predicates.

The target's difficult face is a marked boundary disc attached to a Hamiltonian strip, with a specific half-plane insertion coordinate, moving scale, two original Lagrangian labels, retained Sobolev weight/frame, nonlinear correction and uniform control across the complete face carrier. Applying the open-annulus theorem requires a new boundary reflection or half-annulus argument, coordinate compatibility with the actual perturbation and a reconstruction of the native map/energy/class clauses. The estimate alone supplies no right inverse, no small correction, no injectivity or coverage of the gluing map. Much of the target's analogous foundational analysis is already formalized. This remains a possible source for a pinpointed lemma, not an import that closes a collar.

[ArnoldConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/Geometry/SymplecticFloer/ArnoldConjecture.lean) explicitly provides foundations and proved cases: nondegenerate finiteness, autonomous Morse lower bounds, sphere cases and counterexamples without the Hamiltonian hypothesis. It is not a general Hamiltonian/Lagrangian intersection theorem applicable to this proof.

[UnitVectorFlow.lean](https://github.com/google-deepmind/formal-papers/blob/49b5d41e2a5d1ccbb67c171160a8a5edeb37b275/PaperLib/Combinatorics/NowhereZeroFlow/UnitVectorFlow.lean) defines actual unit-vector flows on TauCeti's general `Graph α β`, proves bridge obstructions, even-degree cases and elementary examples, and defines `Graph.JainUnitVectorFlowConjecture : Prop`. Its theorems using the Jain conjecture take `hJ : JainUnitVectorFlowConjecture`; they do not prove it. Replacing the target's existing finite half-edge cubic graph interface would add graph-encoding work without supplying the missing theorem.

The target already uses selectively ported [`NewtonResidual.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Imports/PaperLib/NewtonResidual.lean) and [`TransitionCocycle.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/3367d65f2473ad7ed8255f26ec801dfd400715b0/JainFirst/Imports/PaperLib/TransitionCocycle.lean). Existing native adapters retain the original equations and witnesses. Reusing the whole PaperLib dependency graph is unnecessary for those small benefits.

## 3. What to simplify, and what must remain explicit

1. Use universal finite counts and later specialization; eliminate graph-dependent global involutions. The main new task is attachment to the exact native finite matrix, not development of localization or scalar-extension algebra.
2. Keep the chain retract used by the endpoint, rather than constructing a full two-sided chain homotopy equivalence. Both continuation chain maps are needed; only one composition homotopy is consumed.
3. Use topological collars and boundary parity for characteristic-two finite counts. Smooth dependence of corrected solutions on neck length is stronger than the counting argument needs. Smoothness of each physical solution remains required; continuity of the chosen family, injectivity, local fullness, convergence and collar coverage also remain required.
4. If direct conjugacy of the actual completed Fredholm operators is used to prove symmetry preserves index and surjectivity, retain the exact source/target equivalences and boundary traces. That can replace an index argument via isolation for the symmetry calculation. It does not automatically delete the phase-slice and quotient machinery used elsewhere to prove finiteness, local dimension and collars.
5. Preserve the distinction between an external theorem proving a count identity and an external theorem assuming that identity. The latter may be useful algebra, but cannot be credited as a reduction in unformalized geometry.

The most defensible plan is therefore to exploit the substantial algebra and topology already in the current repository, streamline the geometric statements to the one-sided/topological strength actually consumed, and continue the remaining native disc and continuation constructions in the existing framework. No external import identified by this audit replaces those constructions at a lower adapter cost.
