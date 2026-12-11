# External formalization and literature reuse audit

Date: 2026-12-11. Agent: external_formalization_reuse. Baseline: `5540b7a7cd6707adc3952da36af914702e7d9579`, 52 Open active actions. Scope: read-only primary-source research. No external repository writes, model consultations, compilation, cache copying, or dependency downloads occurred. The current paper and full frontier contracts were read. This report does not change mathematical acceptance or any blueprint status.

## Finding

**No external donor checked here justifies retiring an Open action now: realized net Open effect 0.** Several useful formal theorems exist, but the unresolved adapters are either the same geometric obligations already Open, a mismatch in domain/weights/selected witnesses, or a stronger hypothesis. The useful topology fallback is outweighed by the repository's existing exact proper-ray source, located independently by the topology agent.

This is a bounded search result, not a proof that no better external result exists. GitHub searches, search-engine summaries, README counts, and roadmap aspirations were discovery aids only. Sources listed as checked were opened at the pinned revision and their actual statements/proof bodies were read. No new kernel compilation or transitive axiom audit was performed. In the descriptions below, "source-proved" means a proof term/body is present rather than an axiom or a supplied conclusion; it does not assert a fresh local build.

## 1. Proper rays and one-manifold classification

### A. Topological classification: Steven Sivek

Repository: [stevensivek/1-Manifolds](https://github.com/stevensivek/1-Manifolds/tree/d69dbf558b0c9d9aabb37149a776186bd1c3d9b3), pinned commit `d69dbf558b0c9d9aabb37149a776186bd1c3d9b3`.

Actual theorem [OneManifold/Main.lean:45](https://github.com/stevensivek/1-Manifolds/blob/d69dbf558b0c9d9aabb37149a776186bd1c3d9b3/OneManifold/Main.lean#L45):
`real_or_circle_homeomorph_of_one_manifold` takes a connected, second-countable Hausdorff space with `ChartedSpace (EuclideanSpace ℝ (Fin 1)) M` and returns
`Nonempty (M ≃ₜ ℝ) ∨ Nonempty (M ≃ₜ Circle)`.
[Main:64](https://github.com/stevensivek/1-Manifolds/blob/d69dbf558b0c9d9aabb37149a776186bd1c3d9b3/OneManifold/Main.lean#L64) gives the component version. This is topological: it does not require smoothness. Main, Noncompact and SecondCountable source bodies were opened; this is a genuine classification development, not a record assuming the dichotomy.

Compatibility: Lean `v4.30.0-rc1`, versus this project's `v4.36.0`. The complete Git tree has no LICENSE file; no conclusion about permission to copy/redistribute it is assumed. The source can still identify a proof strategy. Fresh import-closure and axiom checks were not run.

Instantiation target: the same original strip quotient Y carrying the escaping corrected curve c. Full contract adapters still needed:

1. Construct real chart typeclass from the original local-real charts, with the original topology.
2. Restrict to a connected, second-countable open charted neighborhood containing the entire image of c, or prove second countability of the original component. The generic contract does not assume second countability. A countable union of charts meeting the compact images c([n,n+1]) is a plausible route, but was not proved here.
3. Exclude the circle case using original escape from every ambient compact set; preserve the inclusion topology and compactness.
4. In the real coordinate, prove an escaping continuous curve eventually chooses one end. Construct last-visit times with t_(n+1) ≥ t_n+1.
5. Produce one injective proper ray with **exact strict tail image equality**, not just an arbitrary ray in the same component/end.
6. Construct the pointwise old-time reader theta in the stipulated original windows, integer readback, bounded prefixes and the two-sided divergence criterion.
7. Transport open embedding, properness, and all tail equalities back to the same Y; retain original selected corrections, marks, full chords, classes and physical scales.

None of (4)-(7) is the donor theorem's conclusion. Thus this cannot simply replace `generic-topology--proper-ray` by a classification citation.

Current assessment: **backup only, net 0**. The topology agent located the project's own `JainFirst/Topology/ProperRay.lean`, `exists_exactProperRay`, with exactly the weaker Hausdorff/locally-real hypotheses and exact-tail/theta conclusion; its acceptance is handled by that agent. External classification adds no pruning advantage over accepting that existing direct implementation.

### B. Smooth classification: ATLAS

Repository: [Deicyde/atlas-lean](https://github.com/Deicyde/atlas-lean/tree/035e1808ca0c8983682b74153a02628d616d77ce), pin `035e1808ca0c8983682b74153a02628d616d77ce`.

[OneDimensional.lean:3350](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Geometry/Manifold/OneDimensional.lean#L3350):
`connected_boundaryless_one_manifold_classification` requires `ChartedSpace E1 M`, `IsManifold (𝓡 1) ∞ M`, T2, Connected, SecondCountable; it gives a diffeomorphism to Circle or E1. [Line 5413](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Geometry/Manifold/OneDimensional.lean#L5413) similarly classifies compact connected smooth boundary one-manifolds as Circle or [0,1].

The file is ~244 KB and has actual proofs via Riemannian metric/unit-speed curves. Despite the namespace ending in `OneDimensionalWanted`, these two declarations are **theorems with proof bodies**, not Wanted axioms. The full file and its sole non-Mathlib dependency `RiemannianMetricExistence.lean` were fetched and scanned for placeholders; the classification statements and relevant proof spans were inspected. No `sorry`, `admit` or custom `axiom` declaration was found in that static scan. This is static source inspection, not a new kernel axiom receipt.

Compatibility: Lean/Mathlib v4.35.0; root LICENSE contains Apache 2.0 text preceded by an ML-use notice, which should be retained/assessed if code is imported. All Sivek route adapters remain, plus a smooth atlas/compatibility adapter absent from the generic contract. Boundary parity requires identifying the donor's manifold boundary with the **original complete face carrier**, and proving compactness and selected-collar attachment first. Those are geometric inputs, not consequences of classification. **Net 0.**

### C. Compact topological boundary classification: Sweeney

Repository [sweeneyde/1mfld](https://github.com/sweeneyde/1mfld/tree/83e961ba28dd8182e7bae844756aba614eb1512e), pin `83e961ba28dd8182e7bae844756aba614eb1512e`; Lean/Mathlib v4.33.0; Apache 2.0.

[Solution.lean:14](https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/Solution.lean#L14) states:
`OneMfld.homeomorph_circle_or_unitInterval`
for Compact, Connected, T2, `ChartedSpace NNReal M`, with conclusion `Nonempty (M ≃ₜ Circle) ∨ Nonempty (M ≃ₜ {x : ℝ // 0 ≤ x ∧ x ≤ 1})`.
It calls the actual data-valued proof `classification` in [Classification.lean:406](https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Classification.lean#L406). Both were opened. README reports only the three standard axioms for classification; no fresh audit was run.

This is a clean potential parity donor, but compactness, the full original boundary atlas, equality of topological boundary with all retained faces, and component decomposition must already be constructed. It supplies neither the current proper ray nor analytic gluing/coverage. Boundary parity is already generic proved infrastructure in the chosen route. **Net 0.**

### D. Tau Ceti proper path chains

The current pinned dependency already contains [TauCeti/Topology/Connected/ProperRay.lean:138](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Topology/Connected/ProperRay.lean#L138), `exists_locallyFinite_range_path`.

It requires locally compact, sigma-compact, Hausdorff, locally path-connected X with no compact connected component, and produces points z_i,k and paths q_i,k with locally finite ranges. This ensures escape, but does **not** make the concatenation injective and does not identify it with the original c tails or supply theta. Current toolchain v4.36.0 and Apache 2.0; no package migration needed. The original task already supplies an escaping c. **Net 0.**

## 2. Generic Fredholm, implicit-function, and gluing results

### A. ATLAS index homotopy invariance

[ATLAS FredholmIndexHomotopy.lean:64](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Analysis/Normed/Operator/FredholmIndexHomotopy.lean#L64) proves `index_eq_of_preconnected`:
for a norm-continuous family gamma of Fredholm operators on one preconnected parameter set, gamma(x).index = gamma(y).index. It requires the complete field and source, but no finite-dimensional target. Lines 80 and 89 specialize to paths. The source uses Mathlib `IsFredholm.eventually_nhds_index_eq`; the whole file was opened and has no proof placeholder/custom axiom. The same file explicitly says full compact-perturbation invariance is not proved there.

Instantiation to `breaking-recovered-index-one` still requires:

1. Identify the original retained phase slice and true preglue state derivative at the original weight.
2. Supply the actual slice isomorphism, full phase surjectivity and codimension/index calculation.
3. Construct a norm-continuous derivative path in **fixed original completed source and target** between preglue and corrected zero; original neck/source/frame identifications cannot be assumed.
4. Prove all operators Fredholm, or the actual quantitative norm bound ensuring it.
5. Identify path endpoints with the literal chart linearizations at the same native recovery; onto-only transfer is insufficient.

The project already uses Tau Ceti `index_eq_of_segment` / `index_eq_of_preconnectedSpace`, and has a more direct quantitative theorem `ContinuationBreakingIndex.fredholm_index_one_of_quadratic_remainder`. Thus this donor does not remove a missing premise. **Net 0.**

### B. FormalCommons reusable extensions

Repository [FormalCommons/symplectic-geometry](https://github.com/FormalCommons/symplectic-geometry/tree/31433241a7c1630fd0d44dc26e15bb4f62096630), pin `31433241a7c1630fd0d44dc26e15bb4f62096630`, Apache 2.0, Lean v4.37.0-rc1 (newer than this repository). The complete tree was inspected; relevant actual source opened:

* [Analysis/Normed/Operator/Fredholm.lean:31](https://github.com/FormalCommons/symplectic-geometry/blob/31433241a7c1630fd0d44dc26e15bb4f62096630/SymplecticGeometry/Analysis/Normed/Operator/Fredholm.lean#L31):
`ContinuousOn.isFredholm_of_isPreconnected_of_continuousLinearEquiv` extends Tau Ceti's connected-family Fredholmness theorem to target F with a supplied isomorphism to a Hilbert space H. Still requires closed range and finite-dimensional kernel at **every** parameter, plus one Fredholm member.
* [Analysis/Calculus/Implicit.lean:46](https://github.com/FormalCommons/symplectic-geometry/blob/31433241a7c1630fd0d44dc26e15bb4f62096630/SymplecticGeometry/Analysis/Calculus/Implicit.lean#L46):
`HasStrictFDerivAt.exists_openPartialHomeomorph_fst_eq_snd_snd_eq` straightens F:A×B→Q while preserving the B coordinate, assuming B and Q finite-dimensional and the A derivative onto.

These are real proofs, not native Floer compactness/gluing theorems. For the first, the actual weighted Lp target would need an appropriate Hilbert-space equivalence (not automatic for the retained p), every-parameter estimates, and original operator/source identifications. It proves Fredholmness, not the desired integer index. For the second, the retained residual's target is an infinite-dimensional section space; a finite-dimensional Lyapunov–Schmidt reduction would first need the actual bounded split inverse, same tube/remainder/zero correspondence and full atlas/overlap construction. Those are the work being sought. The repository's own generic Banach Newton and Lyapunov–Schmidt tools already cover the applicable abstract step. **Net 0.**

### C. Tau Ceti vortex right inverse

Already-pinned [Vortex/RightInverse.lean:125](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/PDE/Vortex/RightInverse.lean#L125), `exists_continuousLinearMap_integral_inner_gaugeFixedAdjoint_eq_of_mul_le`, gives a bounded **weak L2 right inverse** of the gauge-fixed plane vortex operator from a positive adjoint lower bound. Line 511 gives an exponential weighted estimate. Whole source opened.

The plane vortex operator on ℂ→ℝ4 is not the retained mixed Cauchy–Riemann strip/disc operator. The missing adapters are: native operator/adjoint identification, actual uniform adjoint coercivity on original normalized slice, L2→retained weighted W1,p estimates including boundary trace, bounded/continuous source representatives, nodal splicing with original fixed nodes and scale-uniform constants, and original target/readback equality. No geometric gap or uniform coercivity is supplied by the generic existence argument. **Net 0.**

## 3. Existing Morse/Floer formalizations

Repository [t4v1/damian_formalizare](https://github.com/t4v1/damian_formalizare/tree/545ebb1a7d4c55299b1f59787a7ff0d4d703af27), pin `545ebb1a7d4c55299b1f59787a7ff0d4d703af27`; Apache 2.0, Lean/Mathlib v4.34.1. Opened Ch9, Ch10, Ch11, Ch12, Ch14, Ch16 and README; no bulk checkout.

This contains substantial real analysis, including compact-perturbation Fredholm results in Ch16, but its **relevant exact interfaces assume the missing geometry**:

* [Ch9:402](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch9.lean#L402): broken-trajectory consequence supplied as `BrokenPairs`. Its status discussion at lines 123–150 explicitly excludes the moduli boundary/gluing theorem and geometric preglue/source work.
* [Ch10:352](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch10.lean#L352): `IsFredholmOfIndex` **defines** the desired Fredholm property plus desired index as data. [Ch10:361](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch10.lean#L361) compares two indices assuming each formula.
* [Ch11:785](https://github.com/t4v1/damian_formalizare/blob/545ebb1a7d4c55299b1f59787a7ff0d4d703af27/MorseFloer/Part2/Ch11.lean#L785): continuation homotopy counts satisfy an explicitly supplied boundary identity. `transfer_homotopy` at 805 proves the algebra from it. Lines 35–41 and 1035–1037 explain the geometric hypotheses.

All missing adapters for the Jain route: actual original moving-boundary residual and completion; chosen regular member with relative boundary atlas; energy/compactness and ordered full-chord limit chains; all parameter and neck convergence; physical preglue/source/frame/phase/inverse/remainder/coverage packages; complete boundary identity with original signed relative class and generic-field characters; actual index attachment; equality to the same selected ordinary count matrices. Supplying these would discharge the present Open work by hand. Replacing them by a `BrokenPairs`/homotopy hypothesis merely restates that work. The periodic Hamiltonian-orbit setting would additionally require Lagrangian-boundary and weighted-curved-operator extensions.

Axioms: README's one global sorry is the Arnold conjecture on the torus. This audit does not claim that all dependency closures of every declaration inspected exclude it; no donor is adopted. The decisive rejection is the explicit theorem premises, independent of that sorry. **Net 0.**

## 4. Genus-zero Gromov compactness

Repository [psuarezserrato/gromov-genus0-compactness](https://github.com/psuarezserrato/gromov-genus0-compactness/tree/d7ba91f4b0543560fc2db14e2ce038f0ad5fd7db), pin `d7ba91f4b0543560fc2db14e2ce038f0ad5fd7db`; Lean/Mathlib v4.35.0. Root license says AGPLv3 subject to an additional noncommercial restriction. Main, GenusZero, Target, README and license opened; full tree inventoried.

Actual master [Main.lean:880](https://github.com/psuarezserrato/gromov-genus0-compactness/blob/d7ba91f4b0543560fc2db14e2ce038f0ad5fd7db/GromovCompactness/Main.lean#L880), `gromov_compactness_genus_zero_of_bounded_geometry_certs`, has real assembly and stable-tree conclusions, but still takes:

* `UniformNormalChartCertificates`;
* `SmoothConcentrationExtractProperty` for the same sequence/threshold;
* `Bubbling.OneLevelCertificate`;
* required conformal rotations.

[GenusZero.lean:862](https://github.com/psuarezserrato/gromov-genus0-compactness/blob/d7ba91f4b0543560fc2db14e2ce038f0ad5fd7db/GromovCompactness/Compactness/GenusZero.lean#L862) exposes the extraction premise: after energy-measure convergence, it already supplies a global J-holomorphic principal limit, smooth local convergence off the concentration set, and exact energy-measure decomposition into the principal part plus point defects. Master wrappers do not prove this from bare bounded energy.

Instantiation to `continuation-homotopies--parameter-bubble-extraction` / `parameter-limit-energy` would need:

1. Retained native map/target metric and energy integral identified with the donor.
2. Extend fixed-J closed CP1 domain results to noncompact Hamiltonian strips with two actual moving Lagrangian boundary tracks; ordinary reflection is unavailable for arbitrary selected moving tracks/J/H.
3. Preserve the same parameter, full endpoints, ordered strip levels, physical translation/scale readbacks and selected subsequence.
4. Prove the donor's own concentration extraction and one-level certificates for those original maps, including boundary discs, no-neck energy, and energy identity.
5. Add original signed labelled relative-class conservation, Maslov/Fredholm index bookkeeping, and native moduli topology. These are not sphere-tree combinatorics.
6. Prove relative-parameter/neck uniformity and continuity required by homotopy compactification.

The nonconstant CP1 and fixed-J hypotheses do not apply to the retained strip sequence. Real tree assembly may be a future design reference, but not a supplier of the current native extraction/energy contracts. README's standard-axiom audit claims were not independently recompiled here. **Net 0.**

## 5. Alternative graph routes and literature conventions

### A. Equiangular-immersion and graph composition route

Primary source: Houdrouge–Miraftab–Morin, [arXiv:2602.21526v1](https://arxiv.org/html/2602.21526v1), submitted 25 February 2026; CC BY 4.0 preprint. Full HTML inspected.

* Theorem 1: a cubic graph has an equiangular S2 immersion **iff** it has an S2 flow.
* Theorem 17: composition preserves S2 flow when both component graphs already have it.
* Theorem 29: l-fold cover by sphere-flow subgraphs H_i gives a sphere flow in dimension sum(j_i)+n−1.
* Corollary 30: bridgeless gives S6; stated conditional cover conjectures give S5/S4.

These do not prove the required existence for all bridgeless cubic graphs. To replace the entire analytic route one would need a new universal immersion construction or a reduction of every bridgeless cubic graph to the composition base cases; neither is supplied. Projecting an S6 flow to R3 does not preserve all unit norms; a common rank-three realization is a missing theorem, not an adapter convention. Formalized linear algebra, graph decompositions and real algebraic geometry can shorten technical pieces but do not supply that existence statement. **Net 0.**

GitHub search result [gexahedron/unit-vector-flows](https://github.com/gexahedron/unit-vector-flows/tree/5ede19ae4b4ebf18ee6c2ba4ad9ba21f01ef6fcf) is pinned at `5ede19ae4b4ebf18ee6c2ba4ad9ba21f01ef6fcf`. Its actual README and Lean path concern the finite counterexample to **Jain's second** conjecture, not a general proof of the first. Its Lean toolchain is v4.26.0-rc2. It is not independent evidence for the current target.

### B. Biran–Cornea cone decomposition

Primary source: Biran–Cornea, [Lagrangian cobordism I, JAMS 26 (2013)](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf), DOI 10.1090/S0894-0347-2012-00756-5. Theorem 2.2.1, pp.297–298, gives cone decompositions of **chain complexes** CF(N,L_i) and a quasi-isomorphism for a monotone cobordism, with the Lagrangians uniformly monotone. Section 2.1.1 makes the common Maslov-two disc count part of uniform monotonicity. Remark 7.1.1 permits finite base coefficients under the fundamental-group condition; it does not remove the uniform-disc-count/chain-complex requirement.

The simply-connected ambient condition is already used in the current paper. The active proof intentionally transports ker(D)⊆im(D) without assuming D²=0 at every stage. Replacing its concrete triangular/intertwining/homotopy identities by Theorem 2.2.1 would require:

1. Show all the original generically weighted stage/test/cobordism objects satisfy the appropriate common **weighted** potential condition; the unweighted d_L statement does not by itself establish it.
2. Build the actual selected-data chain complexes and weights over the same rational-function field, including full path and signed class conventions.
3. Formalize the geometric theorem or provide a checked native count-level realization.
4. Compare the auxiliary cylindrical data with the exact selected ordinary count matrices; an abstract quasi-isomorphism does not identify matrices.
5. Retain regularity, compactification, pregluing, full-boundary enumeration and no-bubble proofs needed by that theorem.

The ordinary theorem has no checked Lean realization located in this search. Treating it as a new axiom is not formalization reduction. Imposing D²=0/common potential at all current stages is an additional unproved requirement. **Net 0.**

The related [Lagrangian cobordism and Fukaya categories](https://dms.umontreal.ca/~cornea/revlcob-fuk.pdf), section 2.4.1, likewise assumes equal d_L and a common monotonicity constant for ordinary Floer homology. Passing to a derived Fukaya category would add higher polygons, coherence and categorical comparison work.

### C. Sign/coordinate conventions

The current paper already handles X_H sign conversion by K=-H, transposes **every** endpoint and continuation matrix together under endpoint reversal, uses finite coefficients from simply connected ambient, and keeps physical-scale estimates in original coordinates. These changes do not eliminate normalization, weighted operator estimates, full chord paths, relative class addition, or selected-witness attachment. In particular no convention turns weighted translation into an isometry or identifies independently selected ordinary/cylindrical operators. **No further analytic action can be removed merely by these conventions.**

## Search limits and remaining leads

* GitHub code/repository searches covered one-manifold classification/proper rays, Floer, symplectic geometry, generic gluing/implicit/Fredholm results, and S2-flow names; general web searches checked the corresponding literature.
* [hrmacbeth/symplectic](https://github.com/hrmacbeth/symplectic/tree/acc509702046aaae6a3c9be4546d5735ad7450cf), pin `acc509702046aaae6a3c9be4546d5735ad7450cf`, is a small symplectic linear/topological library (its full tree and root imports were opened), not a Floer gluing library; no theorem donor was nominated.
* `openai/math` code search at indexed commit `231fff3d84657fd4e36282e32c099d048bbe6b68` found smooth chart gluing and many domain-specific applications, while "Floer" returned preprint material. This is only an unverified negative search lead; no absence claim is made for its enormous library.
* rkirov/jordan_pick's proper-ray development was found, but it constructs new surface rays rather than the prescribed c-tail/old-time reader. Since the pinned Tau Ceti source already supplies path chains and local exact proper-ray source exists, a full donor audit was not pursued.
* The web's Hexagon v3 S2-flow abstract uses an older Smith/Fukaya/matrix-factorization route. It is this project's author's prior route, not independent evidence, and was not used to reintroduce archived tasks.
* A fresh independent referee should check any source actually selected for adoption. This report recommends **no external adoption** and claims no reduction from it.

## Handoff

Realized external reduction: **0 Open actions**. Useful fallback sources and exact rejection reasons are above. The most valuable positive discovery for the campaign is a *local* one made by the topology agent: an exact proper-ray implementation already exists and can be evaluated under the existing acceptance policy, without classification donor adapters.

