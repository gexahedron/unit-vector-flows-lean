# Revision 6 formalization plan

This is the plan for the finite-jet and torus-generation proof, recorded before
the switch to revision 11. Its section numbers refer to the revision 6
manuscript. The current pairwise route has a separate plan. [Revision 6
paper](../paper/v2_simplified_main/torus_generation_route.pdf) · [Revision 6
blueprint](torus_generation.html) · [Current plan](../leftover_plan.md).

## Gate 0. Verify the conditional theorem

Use the pinned Lean 4.36.0 toolchain, Mathlib and Tau Ceti. Check the current
sources of the simplified branch, its aggregate import, and the v1 compatibility
endpoint. Record which dependencies and separately checked leaves were rebuilt.
For the v2 audit, run

```sh
lake --wfail build +JainFirst.Simplified:olean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
```

The revision 6 focused build and all 69 axiom checks passed, including the
exact graph implication. The public aggregate was compiled against the installed
dependencies and its 1,524 axiom checks passed against that module. The v1
final audit and the construction-progress aggregate also passed.

For the final unconditional theorem, rebuild the repository and its maintained
leaf audits on the same source snapshot. Check the exact proposition and every
mathematical premise alongside the axiom baseline of `propext`,
`Classical.choice` and `Quot.sound`.

## Gate 1. Fix the data for the simplified proof

Enumerate the edges and choose a binary circulation with value one at each
distinguished edge. Its coefficient in a distinct power of θ prevents
cancellation. The resulting rational-function weights satisfy every vertex
equation. Set λₑ = fₑ⁻¹ and qₑ = λₑ². The native Floer endpoint uses the
permitted finite binary extension and its embedding into the geometric field.
[Polynomial circulation](../JainFirst/GraphPolynomialFlow.lean) ·
[Square weights](../JainFirst/SquareGraphWeights.lean).

Keep both graph lifts and the same source count category for the two graph branes
and the critical torus. Equip the torus with the specified square-root
monodromies. Use the actual unit cocycle when shifting the pole classes.
[Source jet](../JainFirst/PaperFaithful/ClosedOpenJet.lean).

## Gate 2. Construct the regular analytic data and integer indices

Complete the weighted Cauchy–Riemann analysis on the selected geometry and the
local product models. Reuse the selected end models, unary parity, strip regularity,
weighted Sobolev estimates, centre replacement and Sard–Smale selection.
Construct the one-ended capping operators, bounded end identifications and
linear gluing maps. Disc Riemann–Roch and excision must identify the **relative
integer index** with the chosen local degree lifts, including domain parameters
and the translation quotient. This supplies parity and the integer index of strips on the vertex product and the critical torus.

Complete nearby-solution recovery, decay, variation and evaluation
transversality for the data actually counted. The energy/area bound is uniform
at each fixed arity. For the product keep Hamiltonian terms supported in the inner
Weinstein neighbourhood. Fix Jₜ = J₀ at t = 0, 1 and choose the interior strip perturbations in a small neighbourhood of J₀. Use variations at interior-time slice-injective
points to achieve regularity. A rescaled boundary disc then sees J₀.
Seidel §§8–12, Oh II §§14–15 and Robbin–Salamon give the analytic inputs with
the adaptations to punctures and totally real boundary conditions recorded in
the blueprint. [Native analysis](../JainFirst/Unconditional/Final/Native/NativeAnalysis.lean).

## Gate 3. Prove compactness and finite class support

Extend the selected strip extraction and no-neck estimates to one subsequence
carrying all principal levels, ghost components, disc and sphere trees, marked
points and limiting perturbation data. Prove energy equality and additivity of
the integral capped class along those strata. Combine relative index,
monotonicity and incidence dimensions to classify the possible low-dimensional
faces. Prove finiteness both across classes and within each realized class.
For the product models, identify the rigid-strip index and bound the Hamiltonian energy
error. Prove class-zero confinement below the escape threshold for the local
strips and their continuation.

Use the specified convergence and boundary maps for the operations that
contribute to the source polygons, torus operations, marked and annular counts. The compactness
statements and their references have separate nodes for the different families.
[Extraction and finiteness contracts](../JainFirst/NativeInterface/V2/Boundary.lean).

## Gate 4. Glue the native boundaries and identify the counts

Use the existing pregluing, kernel frames, slice coverage and parametric Newton
estimates on each physical face. Construct uniform right inverses, correct the
approximate solutions and prove continuity, uniqueness modulo the prescribed
symmetries, and coverage near the stratum. Match the resulting collars to the
face maps of Gate 3. This gives finite rigid loci, compact one-dimensional
families and their weighted boundary identities. Carry out the marked,
continuation and annular versions for their own moduli spaces.
The graph endpoint consumes the indicated source compactifications and parities.
On the torus, realize the coherent low-arity counts and the boundary identities defining the source closed–open map.
[Source premises](../JainFirst/Unconditional/Final/DirectAnalytic.lean).

## Gate 5. Construct the product self-Floer calculation

In the fixed product complex structure a Maslov-two disc has a single
nonconstant component. The three trine counts have equal evaluation degree,
and their weights sum to zero. A minimal disc in vertex v has boundary
transport 1 + εᵥ, so both vertex-product curvatures vanish. The two
hemispheres in each critical circle factor similarly acquire equal weights.
[Trine boundary bit](../JainFirst/Unconditional/PSS/MixedTrineStrips.lean) ·
[Simultaneous transport](../JainFirst/SeveralInfinitesimals.lean).

Construct one small Hamiltonian on the full product with all boundary bits in
K ⋉ Kᴵ. Identify each relative class and its labels on the same rigid fibre.
Prove the mixed square, class-zero confinement and a single coefficient-natural
Morse comparison. Its ordinary part preserves total degree and has a left
inverse. Its first-order chain equations identify coordinate raising after
transport to the common basis. The index bound puts positive-Maslov terms in
lower degrees. Lean deduces vanishing of the entire differential for height
three on trines and height one on circles. [Product strip comparison](../JainFirst/Unconditional/PSS/ProductInfinitesimalStrips.lean) ·
[Filtered induction](../JainFirst/SeveralRaisingOperators.lean).

## Gate 6. Pass the even classes to the graph complexes

Identify the parity of the vertex minimum and compute the even parities of
the antidiagonal height-function chords. Use the actual graded continuation
maps and their homotopy inverses to carry the even classes to the selected
graph complexes. The vertex minimum pairs to one with its coordinate functional.
[Graph assembly](../JainFirst/Simplified.lean).

## Gate 7. Realize the raw jet of the source closed–open map

Construct the pointed, uncurved comparison from the native critical torus to
a strictly unital strong superfiltered exterior model. Check the binary
commutation of the degree-one generators. Choose relative perturbation data
for the nullary and unary pole and unit counts. Subtract λᵢ CO(1) from CO(xᵢ)
before transfer to get the protected diagonal linear jet.

Evaluate the full Hochschild cocycles and their square primitives over the
squarefree tower. Keep the unit-slot error in yᵢ² = (Ag)ᵢ + P bᵢ. Show that bᵢ
has zero constant term on each separate K[u]/(u³) probe and identify the
residue matrix from its quadratic coefficient. Identify gᵢ with the squarefree
partial of P. Lean proves divisibility by P, then P = gᵢ = 0. Evaluation now
descends to cohomology, where the diagonal top jet proves injectivity on the
actual quantum incidence basis. [Raw source jet](../JainFirst/PaperFaithful/ClosedOpenJet.lean) ·
[Gradient argument](../JainFirst/IteratedDualGradient.lean) ·
[Finite-jet supplement](../paper/v2_simplified_main/finite_jet_generation.pdf).

## Gate 8. Construct the counted generation data and retracts

Prove the unital closed–open product law on the actual incidence classes,
including the square relations and top product. Construct the source
Hochschild chains, separating pairing on the closed–open image, open–closed
adjunction, annular Cardy identity and counted homotopy units. These inputs
and the injection of Gate 7 imply split-generation and supply retracts of
finite torus twists. [Counted generation](../JainFirst/PaperFaithful/FiniteSmithGeneration.lean).

## Gate 9. Construct the direct comparisons for finite source twists

Transport finite source twists and their unary and binary operations along
the pointed comparison to the strong model. For the two resulting twists X
and Y, construct their finite formal matrices d, the four unary maps L and
the primitive H for the binary composition defect on cycles. Verify the
curvature, chain and homotopy identities from the source operations. Construct
the one-summand Koszul contraction and establish the exterior-degree and
finite summand-filtration bounds. Lean corrects the contraction, inverts the
four resulting cohomology isomorphisms and proves that the matrix presentation
preserves composition. [Direct twist matrices](../JainFirst/DirectTwistMatrices.lean) ·
[Formal torus comparison](../JainFirst/FormalTorusComparison.lean).

A projection that becomes a boundary at the origin has a lifted primitive h.
The closed inverse of 1 − (e − Dh) then supplies a primitive upstairs. Only
vanishing of the mixed corner descends coordinate by coordinate. Over the
residue field a rank-one map joins the surviving projection images.
[Formal projection corners](../JainFirst/FormalProjectionCorners.lean).

## Gate 10. Identify the comparisons on the chosen counts

Match the product strip labels, the confined comparison and graded
continuations to the graph weights. Identify the protected jet with the
source map used by Cardy. Verify that the matrices and the binary homotopy
present the actual source twists in the same category as the graph retracts.

## Gate 11. Assemble the unconditional theorem and its consequences

Construct `JainFirst.Simplified.WitnessConstruction` for graph inputs carrying the chosen finite square weights,
keeping the counts, classes, units and matrix comparisons on the same chosen data. Apply
`jainFirstConjecture_of_witnesses`, export a theorem of type
`JainFirst.JainFirstConjecture` with no mathematical premise, then rerun Gate 0
and the exact-type and axiom audits. The conditional implication is implemented.
The construction and unconditional audit are open.

The prescribed-rotation corollary (§6.1) additionally needs background and
rotation transport. The real-algebraic-coordinate corollary (§6.2) needs the
real-closed-field transfer. Each has its own endpoint in the blueprint.

## Alternative edge-cobordism argument

The local draft in `archive/v3_claude_cone_main` replaces torus generation with
successive edge surgeries and a four-generator vertex calculation. It would
remove the closed–open, Cardy and formal-matrix constructions for the graph
theorem. Two steps need additional geometric arguments.

- **Vertex nonvanishing (Lemma 5.6, §5.3).** Schmäschke's hypothesis (M) requires all
  Maslov periods of the pair to be divisible by an integer at least three. A
  hemisphere on the torus gives a period of two for this pair. The axial-disc
  doubling argument identifies the unperturbed strips of area π. To identify
  the coefficients of the perturbed four-generator Laurent family, prove
  compactness and gluing for those labelled half-discs and the Morse arcs
  below the first disc-bubbling energy 2π, or construct the curved cascade
  family with its specialization. The final algebra takes only a local-ring
  argument. If εa belongs to m² and a belongs to m outside m², invertibility
  of ε would force a into m². [Schmäschke, hypothesis (M) and Theorem 1.1, pp. 2–3](https://arxiv.org/pdf/1606.05327#page=2).
- **Weighted cone (Proposition 3.1).** Biran–Cornea's Theorem 2.2.1 uses universal Novikov
  coefficients. The graph proof uses relative-character weights over K.
  Compute the weighted Maslov-two obstruction through a point far out on a
  cylindrical end, justify confinement of those discs to the end, and prove
  finiteness of the weighted continuation counts for
  the horizontal isotopy. The triangular end complex then gives the required
  two-out-of-three implication. [Biran–Cornea, Theorem 2.2.1 and Lemma 4.4.1](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf).

## Blueprint maintenance

Update the milestone statuses and Lean evidence in `blueprint/milestones.json`
and the source locations in `blueprint/math-references.json`, then run
`python3 blueprint/build.py`. The v2 structure has 209 nodes and 401 arrows.
[Blueprint build and freeze policy](../blueprint/README.md).

## Public mathematical sources

The blueprint popups give the editions, sections, pages and search phrases used
for the active argument. The list also includes background for the earlier local
calculations.

- [Paul Seidel — Fukaya Categories and Picard–Lefschetz Theory](https://ems.press/books/zlam/2). EMS, 2008.
- [Yong-Geun Oh — Symplectic Topology and Floer Homology, Vol. II](https://www.cambridge.org/core/books/symplectic-topology-and-floer-homology/CAD2E29443A70E96F6CCCF36E40386B9). Cambridge University Press, 2015.
- [Dusa McDuff and Dietmar Salamon — J-holomorphic Curves and Symplectic Topology](https://doi.org/10.1090/coll/052). Second edition, AMS, 2012.
- [Fukaya, Oh, Ohta and Ono — Lagrangian Intersection Floer Theory](https://doi.org/10.1090/amsip/046.2). Parts I–II, AMS/IP, 2009.
- [Jack Smith — Hochschild cohomology of the Fukaya category via Floer cohomology with coefficients](https://sigma-journal.com/2026/013/sigma26-013.pdf). SIGMA 22 (2026), 013.
- [Thomas Kragh — Homotopy equivalence of nearby Lagrangians and the Serre spectral sequence](https://arxiv.org/pdf/1505.07359v2). Section 2, especially PDF p. 6.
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
