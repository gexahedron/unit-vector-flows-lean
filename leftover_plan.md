# Remaining formalization plan

The target is the unit-vector-flow statement for every finite bridgeless
multigraph. The v2 paper gives the mathematical proof. The Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`, conditional on
`JainFirst.Simplified.WitnessConstruction`. Constructing the geometric witness for the chosen square weights is open. [Simplified paper](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[Lean endpoint](JainFirst/Simplified.lean) · [Proof blueprint](blueprint/index.html).

## Gate 0. Verify the conditional theorem

Use the pinned Lean 4.36.0 toolchain, Mathlib and Tau Ceti. Check the current
sources of the simplified branch, its aggregate import, and the v1 compatibility
endpoint. Record which dependencies and separately checked leaves were rebuilt.
For the v2 audit, run

```sh
lake --wfail build +JainFirst.Simplified:olean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
```

The focused audit pins the exact conditional implication and checks the axiom sets of its algebraic and geometric reductions.
The public aggregate, its audit and the v1 native audit were also checked
against the installed dependencies. A separate compatibility check proves
that extracting the shared definitions preserves the v1 witness proposition
by definitional equality.

The wider targets are `JainFirst`, `JainFirst.Audit` and
`JainFirst.ConstructionProgressAudit`. Run the maintained leaf audits against
the same source snapshot. The axiom baseline is `propext`, `Classical.choice`
and `Quot.sound`. Check the proposition and all its mathematical premises
alongside the axiom list.

## Gate 1. Fix the data for the simplified proof

Enumerate the edges and choose a binary circulation with value one at each
distinguished edge. Its coefficient in a distinct power of θ prevents
cancellation. The resulting rational-function weights satisfy every vertex
equation. Set λₑ = fₑ⁻¹ and qₑ = λₑ². The native Floer endpoint uses the
permitted finite binary extension and its embedding into the geometric field.
[Polynomial circulation](JainFirst/GraphPolynomialFlow.lean) ·
[Square weights](JainFirst/SquareGraphWeights.lean).

Keep both graph lifts and their single chosen source geometry. The torus
pullback carries the finite Laurent quotient of the same background and winding
character. The marked-disc, pole and unit data all refer to its native count.
[Finite torus character](JainFirst/PaperFaithful/FiniteTorusCounts.lean).

## Gate 2. Construct the regular analytic data and integer indices

Complete the weighted Cauchy–Riemann analysis on the selected geometry and the
factor models. Reuse the selected end models, unary parity, strip regularity,
weighted Sobolev estimates, centre replacement and Sard–Smale selection.
Construct the one-ended capping operators, bounded end identifications and
linear gluing maps. Disc Riemann–Roch and excision must identify the **relative
integer index** with the chosen local degree lifts, including domain parameters
and the translation quotient. This supplies parity and the integer index of the trine strips.

Complete nearby-solution recovery, decay, variation and evaluation
transversality for the data actually counted. The energy/area bound is uniform
at each fixed arity. For the trine keep Hamiltonian terms supported in the inner
Weinstein neighbourhood. Fix Jₜ = J₀ at t = 0, 1 and choose the interior strip perturbations in a small neighbourhood of J₀. Use variations at interior-time slice-injective
points to achieve regularity. A rescaled boundary disc then sees J₀.
Seidel §§8–12, Oh II §§14–15 and Robbin–Salamon give the analytic inputs with
the adaptations to punctures and totally real boundary conditions recorded in
the blueprint. [Native analysis](JainFirst/Unconditional/Final/Native/NativeAnalysis.lean).

## Gate 3. Prove compactness and finite class support

Extend the selected strip extraction and no-neck estimates to one subsequence
carrying all principal levels, ghost components, disc and sphere trees, marked
points and limiting perturbation data. Prove energy equality and additivity of
the integral capped class along those strata. Combine relative index,
monotonicity and incidence dimensions to classify the possible low-dimensional
faces. Prove finiteness both across classes and within each realized class.
For the trine, identify the rigid-strip and forward-cap indices, bound the
Hamiltonian energy error, and prove class-zero confinement below the escape
threshold for the local caps and continuation trajectories.

Use the specified convergence and boundary maps for the operations that
contribute to the source, universal, marked and annular counts. The compactness
statements and their references have separate nodes for the different families.
[Extraction and finiteness contracts](JainFirst/NativeInterface/V2/Boundary.lean).

## Gate 4. Glue the native boundaries and identify the counts

Use the existing pregluing, kernel frames, slice coverage and parametric Newton
estimates on each physical face. Construct uniform right inverses, correct the
approximate solutions and prove continuity, uniqueness modulo the prescribed
symmetries, and coverage near the stratum. Match the resulting collars to the
face maps of Gate 3. This gives finite rigid loci, compact one-dimensional
families and their weighted boundary identities. Carry out the marked,
continuation and annular versions for their own moduli spaces.
The graph endpoint consumes the indicated source compactifications and parities.
The torus count has its own finiteness, parity and closed–open boundary fields.
[Source premises](JainFirst/Unconditional/Final/DirectAnalytic.lean).

## Gate 5. Detect the trine and antidiagonal even classes

Keep the product complex structure at the bubbling boundary. The equal
minimal-disc degrees and the weighted sum of the three trine classes give
zero curvature. Choose regular sheared Morse data and four small chords.
Identify the first positive unary fibre with one point of each relative class
and the middle fibre with two of each. The two explicit middle solutions
are transverse and lie in the open flag cells.
[First incidence](JainFirst/PaperFaithful/Pearl2/TrineOrdinaryProductFirstCount.lean) ·
[Middle incidences](JainFirst/PaperFaithful/Pearl2/MiddleUnaryAssembly.lean).

Construct the counted forward comparison caps on the three low inputs.
Use the escape threshold for class-zero confinement and the exact local
Morse–Floer comparison for the three nonzero diagonal coefficients.
Compactify the one-dimensional spaces giving the three forward identities.
Include both class-zero Morse breaks through the top generator, and glue
the shrinking segment to the minimal-disc bubble. Identify the two unary
coefficients with the weighted fibres on these same data. The local algebra
then gives an even cycle and its detector. Realize the antidiagonal model
with two even chords. [Forward-cap reduction](JainFirst/Unconditional/PSS/SelectedForwardCaps.lean).

## Gate 6. Pass the two even classes to the selected category

Identify isolated product strips with a moving strip in one factor and
stationary chords in the others. Match the relative weights and the endpoint
cap gauge in the actual differential. Tensor the local cycles and functionals.
The functional kills boundaries and evaluates to one on the even product
cycle. Every edge-product generator is even. Construct graded continuation
to the two graph self complexes on the same count category.
[Isolated-strip counts](JainFirst/Unconditional/PSS/NarySplitCount.lean) ·
[Product class](JainFirst/Unconditional/PSS/VertexProductClass.lean) ·
[Graph witnesses](JainFirst/Simplified.lean).

## Gate 7. Count over the finite quantum algebra

Apply the quotient S → A, zᵢ ↦ xᵢ, to the actual torus strip and marked-disc
coefficients. In the split torus model the two hemispheres contribute
xᵢ + qᵢ/xᵢ = 0. Lean computes the zero differential and its subset basis.
Identify this model with native torus cohomology and verify that its unit has
nonzero reduction. Establish the pole-divisor formula and
multiplicativity for the same count. The squarefree incidence basis then
determines F(a) = a·F(1), and a primitive coordinate gives injectivity.
[Split differential and homology](JainFirst/SplitTorusDifferential.lean) ·
[Native finite map](JainFirst/PaperFaithful/FiniteTorusCounts.lean) ·
[Primitive-unit lemma](JainFirst/PrimitiveUnitInjectivity.lean).

## Gate 8. Transfer finite injectivity and construct the source retracts

Use Smith’s Theorem C for S/I = A. The (N+1)-st power of the critical ideal in
A vanishes. Identify the finite filtered comparison with the counted source
closed–open map. Realize its Hochschild pairing, the open–closed adjunction,
the annular Cardy identity and the source counted units with their unit-pair
model. Their joint input implies split-generation by T.
[Finite Smith generation](JainFirst/PaperFaithful/FiniteSmithGeneration.lean).

## Gate 9. Realize finite torus twists over the Laurent ring

Construct Smith’s one-object Laurent functor on the actual critical torus.
Relabel twists supported on that torus and identify the finite matrix
totalizations of their images. Both comparisons must preserve composition
on total Hom. The finite filtration gives bijectivity of the extended functor.
[One-object comparison](JainFirst/TorusLaurentComparison.lean).

The remaining matrix and retract arguments are formalized. The parameter
derivative homotopy survives in each quotient. Nonzero idempotents persist,
vanishing corners descend, and a rank-one residue morphism gives a
contradiction. Compressing the resulting total class gives a nonzero morphism
between the original graph objects. [Laurent theorem](JainFirst/LaurentProjectionTheorem.lean) ·
[Retract compression](JainFirst/TorusRetractCorners.lean).

## Gate 10. Check the geometric comparisons on the chosen counts

Check the trine confinement, diagonal caps and three weighted boundary
identities, the product strip identifications, and graded continuation.
For the critical torus check the pole and unit specializations,
finite-coefficient Smith square and Laurent comparison of Proposition
7.1(ii). The blueprint records the corresponding manuscript and source locations.

## Gate 11. Assemble the unconditional theorem and its consequences

Construct `JainFirst.Simplified.WitnessConstruction` for graph inputs carrying the chosen finite square weights,
keeping the counts, classes, units and functor on the same chosen data. Apply
`jainFirstConjecture_of_witnesses`, export a theorem of type
`JainFirst.JainFirstConjecture` with no mathematical premise, then rerun Gate 0
and the exact-type and axiom audits. The conditional implication is implemented.
The construction and unconditional audit are open.

The prescribed-rotation corollary (§6.1) additionally needs background and
rotation transport. The real-algebraic-coordinate corollary (§6.2) needs the
real-closed-field transfer. Each has its own endpoint in the blueprint.

## Blueprint maintenance

Update the milestone statuses and Lean evidence in `blueprint/milestones.json`
and the source locations in `blueprint/math-references.json`, then run
`python3 blueprint/build.py`. The v2 structure has 221 nodes and 426 arrows.
[Blueprint build and freeze policy](blueprint/README.md).

## Public mathematical sources

The blueprint popups give the editions, sections, pages and search phrases used
for the active argument. The list also includes background for the earlier local
calculations.

- [Paul Seidel — Fukaya Categories and Picard–Lefschetz Theory](https://ems.press/books/zlam/2). EMS, 2008.
- [Yong-Geun Oh — Symplectic Topology and Floer Homology, Vol. II](https://www.cambridge.org/core/books/symplectic-topology-and-floer-homology/CAD2E29443A70E96F6CCCF36E40386B9). Cambridge University Press, 2015.
- [Dusa McDuff and Dietmar Salamon — J-holomorphic Curves and Symplectic Topology](https://doi.org/10.1090/coll/052). Second edition, AMS, 2012.
- [Fukaya, Oh, Ohta and Ono — Lagrangian Intersection Floer Theory](https://doi.org/10.1090/amsip/046.2). Parts I–II, AMS/IP, 2009.
- [Jack Smith — Hochschild cohomology of the Fukaya category via Floer cohomology with coefficients](https://sigma-journal.com/2026/013/sigma26-013.pdf). SIGMA 22 (2026), 013.
- [Jack Smith — Superfiltered A∞-deformations of the exterior algebra, and local mirror symmetry](https://arxiv.org/pdf/1910.01096v3). arXiv:1910.01096v3; J. London Math. Soc. 105 (2022).
- [Nick Sheridan — On the Fukaya category of a Fano hypersurface in projective space](https://arxiv.org/pdf/1306.4143v5). arXiv:1306.4143v5, 2016 (127-page version).
- [Paul Biran and Octav Cornea — Lagrangian topology and enumerative geometry](https://msp.org/gt/2012/16-2/gt-v16-n2-p09-s.pdf). Geometry & Topology 16 (2012), 963–1052.
- [Paul Biran and Octav Cornea — Quantum Structures for Lagrangian Submanifolds](https://arxiv.org/pdf/0708.4221v1). arXiv:0708.4221, 2007.
- [Lev Buhovsky — The Maslov class of Lagrangian tori and quantum products in Floer cohomology](https://doi.org/10.1142/S1793525310000240). J. Topol. Anal. 2 (2010), 57–75.
- [Mikhail Khovanov and Paul Seidel — Quivers, Floer cohomology, and braid group actions](https://arxiv.org/pdf/math/0006056v2). Version 2, §5c, proof of Proposition 5.13.
- [Yong-Geun Oh — Floer cohomology, spectral sequences, and the Maslov class of Lagrangian embeddings](https://academic.oup.com/imrn/article-abstract/1996/7/305/749666). IMRN 1996, no. 7, 305–346.
- Jonathan David Evans and Yanki Lekili prove homogeneous-disc regularity and the Maslov-two evaluation result in Lemmas 3.3.1 and 3.5.1 of the accepted version, pp. 7–9. [Floer cohomology of the Chiang Lagrangian](https://arxiv.org/pdf/1401.4073v3).
- [Laurent Lazzarini — Relative frames on J-holomorphic curves](https://doi.org/10.1007/s11784-010-0004-1). J. Fixed Point Theory Appl. 9 (2011), 213–256.
- [Urs Frauenfelder and Kai Zehmisch — Gromov compactness for holomorphic discs with totally real boundary conditions](https://arxiv.org/pdf/1403.6139v2). arXiv:1403.6139v2, 2015.
- [Joel Robbin and Dietmar Salamon — Asymptotic behaviour of holomorphic strips](https://ems.press/content/serial-article-files/17481). Ann. IHP Anal. Non Linéaire 18 (2001), 573–612.
- [Frol Zapolsky — The Lagrangian Floer–quantum–PSS package and canonical orientations in Floer theory](https://arxiv.org/pdf/1507.02253v2). arXiv:1507.02253v2, 2015.
