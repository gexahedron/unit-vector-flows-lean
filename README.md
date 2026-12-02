# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*. Revision 29 uses the ordinary weighted Floer
differential with a variable recording first-coordinate winding. Its derivative
selects the odd-winding strips. This and antipodal reversal give the local
cancellation. A split product and one cobordism per edge give the graph intersection.
[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

**The unconditional Lean proof of Jain’s first conjecture remains open.**
The pairwise endpoint proves the graph theorem from the geometric construction
in `JainFirst.Pairwise.CountWitnessConstruction`. [Lean endpoint](JainFirst/Pairwise/GraphCountEndpoint.lean) ·
[Remaining constructions](leftover_plan.md) · [Interactive blueprint](blueprint/index.html).

## Target

Assign a real Euclidean three-vector of norm one to each labelled edge of a finite
bridgeless multigraph, with outgoing sum minus incoming sum zero at every vertex.
The statement includes loops, parallel edges, isolated vertices, empty graphs and
disconnected graphs. [Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean).

## The pairwise proof in Lean

| Manuscript step | Checked result and geometric inputs |
| --- | --- |
| §§2, 6 | A bridgeless graph supplies a conserved, nowhere-zero circulation over F₂(t). Cubic reduction and sphere intersection recover the original multigraph statement. [Polynomial flow](JainFirst/GraphPolynomialFlow.lean) · [Sphere constraints](JainFirst/SphereIntersection.lean) |
| §§3, 5–6 | The two clean-circle caps have equal trine and torus weights. One integral evaluation on open labelled chains gives the exponent of an actual graph strip and descends to its translation class. For finite isolated carriers this constructs the stage count matrix. [Common cap](JainFirst/Pairwise/NativeCommonCircleCoefficients.lean) · [Graph coefficients](JainFirst/Pairwise/NativeGraphStrips.lean) · [Stage counts](JainFirst/Pairwise/NativeGraphModuli.lean) |
| §4 | Both unbounded ends of the closed lifted trace retract to a finite slab while fixing the sphere coordinates. The finite incoming collars retract onto the compact core, and their external torus surjects on H₁ and on the corresponding relative H₂. Identifying that core in the slab of the full smooth cobordism remains open. [Closed trace and slab](JainFirst/Pairwise/NativeIncomingTraceRetraction.lean) · [Collared pair](JainFirst/Pairwise/NativeTraceCollaredHomology.lean) |
| §5 | The global anti-invariant trine structure agrees with the prescribed models near both circles. For fixed C ≥ 2 and sufficiently small positive ε, each downward fibre in E ≤ Cε has two isolated strips. Their ordinary weights cancel and their first-order sum is a unit for every winding reference. The other fourteen fibres are empty in that window. [Global structure](JainFirst/Pairwise/TrineAntiInvariantExtension.lean) · [Filtered fibres](JainFirst/Pairwise/TrineFilteredNativeCounts.lean) · [First-order count](JainFirst/Pairwise/TrineAntiInvariantLocalCounts.lean) |
| §5 | Differentiating the ordinary twisted square gives commutation with the odd-winding count. This proves vertex cancellation given the full twisted square, its curvature, the two nonzero odd entries, the matrix shape and reversal. Native reversal exchanges strip quotients for the constructed trine datum. Regularity and transport of indices and weights on the full fibres remain open. [Reversal](JainFirst/Pairwise/TrineAntiInvariantData.lean) · [Winding algebra](JainFirst/Pairwise/WindingDeformation.lean) · [Vertex criterion](JainFirst/Pairwise/VertexWindingCriterion.lean) |
| §§5–6 | The actual inserted graph strip has the assembled representative and the common weight ratio. One small scale works at every vertex and the canonical filtered base matrix vanishes. The graph witness requires zero for the full base matrix. [Insertion](JainFirst/Pairwise/GraphNativeInsertion.lean) · [Filtered graph matrix](JainFirst/Pairwise/ScaledTrineGraphCounts.lean) · [Count witness](JainFirst/Pairwise/GraphCountEndpoint.lean) |
| §§3–4, 6 | Ordinary and moving strips satisfy a fixed planar rectangle bound. The signed area of the test-curve collar is bounded uniformly in the round-trip neck length. The end-fibre identifications, compactified moduli and weighted continuation maps remain open. [Moving-strip confinement](JainFirst/Pairwise/NativeContinuationConfinement.lean) · [Planar collar](JainFirst/Floer/ContinuationPlanarCollar.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean) |

For a finite cubic graph with nonempty dart type and the fixed height Hamiltonians, Lean computes the integer Fredholm index difference of two actual strips with the same ordered ends as the Maslov number of their signed square difference. The theorem uses Sobolev exponent 4, sufficiently small positive weights and structures round near the chord graphs. Squaring the determinant makes the boundary phase independent of the orientations of the real frames. The common end contributions cancel directly on the two squares. [Graph-strip index theorem](JainFirst/Floer/V4/PairExistence/RoundGraphCanonicalRelativeIntegerIndex.lean) · [Two-square evaluation](JainFirst/LabelledSquareMaslovEvaluation.lean).

On the product of three 2-spheres, six coordinate hemispheres determine the torus Maslov pairing. For unperturbed block strips with the same ends and tilt parameter 0 < t² < 3, the energy difference is π times the determinant Maslov number. The same-circle count still needs the index and labelled-area identities for the actual Hamiltonian-perturbed trine datum. [Hemisphere calculation](JainFirst/EquatorTorusHemisphereFrame.lean) · [Block energy](JainFirst/Native/BlockClosedDeterminantMaslov.lean) · [Labelled strip area](JainFirst/Pairwise/StripNativeAreaClass.lean).

## Earlier torus-generation proof

Revision 6 gives a more general intersection theorem through finite jets,
torus generation and matrix comparison. Its conditional Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`. [Revision 6 paper](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/torus_generation_route.pdf) ·
[Finite-jet supplement](https://github.com/gexahedron/unit-vector-flows-lean/blob/d5b520e9d290c5247a5c068936f3ad0170bbbde3/paper/v2_simplified_main/finite_jet_generation.pdf) ·
[Revision 6 blueprint and proof status](blueprint/torus_generation.html).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository root.
The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and Tau Ceti.
The focused audit checks the reduced graph implication, both earlier endpoint
conventions, the filtered vertex and graph counts, the graph-strip index on
the signed square difference, the block energy formula, the surgery core
and the cylindrical estimates.

```sh
lake exe cache get
lake --wfail build +JainFirst.Pairwise:olean
lake env lean -j 1 -M8192 -DwarningAsError=true JainFirst/PairwiseAudit.lean
```

The previous proof has a separate focused audit. The public aggregate includes
both endpoints.

```sh
lake --wfail build
lake env lean -j 1 -M12288 -DwarningAsError=true JainFirst/Audit.lean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
```

## Blueprint

The diagram has 369 milestones and 725 dependency arrows. Clicking a milestone
shows its statement, proof status and sources.
[Interactive diagram](blueprint/index.html) · [Reference checks](blueprint/README.md).

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

The local address is `http://127.0.0.1:8765/blueprint/index.html`.

## Attribution

The project uses Tau Ceti’s symplectic geometry and degree theory. Its cubic
reduction and circulation construction follow CDCLean in this project’s graph
and coefficient types. Biran and Cornea provide the cylindrical strip
construction used for edge replacement. [Tau Ceti](https://github.com/TauCetiProject/TauCeti) ·
[CDCLean](https://github.com/openai/cdc-lean) · [Lagrangian cobordism I, §4.4](https://dms.umontreal.ca/~cornea/lcob1-JAMS.pdf#page=18).
