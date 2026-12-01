# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*. Revision 21 uses
weighted Floer complexes of pairs over F₂(t). An antipodal symmetry and a
winding-parity count kill the four-generator vertex differential. Product
strips and one cobordism per edge then give the graph intersection.
[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

**The unconditional Lean proof of Jain’s first conjecture remains open.**
The pairwise endpoint proves the graph theorem from the geometric construction
in `JainFirst.Pairwise.WitnessConstruction`. [Lean endpoint](JainFirst/Pairwise/GraphEndpoint.lean) ·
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
| §4 | The rounded handle and both flattened collars give one proper Lagrangian deformation. The nonpolar circle lift and the smooth overlap with the polar products are checked. The exterior curves, cylindrical ends and identification with the collared core remain open. [Assembled handle](JainFirst/Pairwise/GlobalFlattenedHandle.lean) · [Polar overlap](JainFirst/Pairwise/NativePolarOverlap.lean) · [Relative homology](JainFirst/Pairwise/NativeSurgeryRelativeHomology.lean) |
| §5 | Four actual global strips have energy 2ε. On each circle the displayed pair has equal weights and opposite winding marks. All sufficiently small-energy strips for the fixed global family are confined. The index-one energy bound, varying regular data and exhaustive identification of the isolated strips remain open. [Global strips](JainFirst/Pairwise/TrineGlobalStrips.lean) · [Arc weights](JainFirst/Pairwise/TrineGlobalCapWeights.lean) · [Confinement](JainFirst/Pairwise/TrineGlobalConfinement.lean) |
| §§5–6 | At fixed graph ends and active vertex all assembled strip weights have the same ratio to their local weights. This unit factors out of a zero local sum. Applying the formula to the graph count still requires identifying its inserted representative with the assembled square. [Insertion theorem](JainFirst/Pairwise/GraphInsertedCoefficients.lean) · [Graph endpoint](JainFirst/Pairwise/GraphEndpoint.lean) |
| §§3–4, 6 | Ordinary and moving strips satisfy a fixed planar rectangle bound. The signed area of the test-curve collar is bounded uniformly in the round-trip neck length. The end-fibre identifications, compactified moduli and weighted continuation maps remain open. [Moving-strip confinement](JainFirst/Pairwise/NativeContinuationConfinement.lean) · [Planar collar](JainFirst/Floer/ContinuationPlanarCollar.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean) |

For the selected polygon and cap operators, Lean proves the linear gluing formula and computes the index of the glued disc from its boundary Maslov index. Applying these results to the mixed and cylindrical data requires identifying the corresponding operators. [Index gluing](JainFirst/Unconditional/Polygon/Caps/Excision/AssemblyIndex.lean) · [Glued disc](JainFirst/Unconditional/Polygon/Caps/Excision/GluedCoefficientBound.lean).

## Earlier torus-generation proof

Revision 6 gives a more general intersection theorem through finite jets,
torus generation and matrix comparison. Its conditional Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`. [Revision 6 paper](paper/v2_simplified_main/torus_generation_route.pdf) ·
[Finite-jet supplement](paper/v2_simplified_main/finite_jet_generation.pdf) ·
[Revision 6 blueprint and proof status](blueprint/torus_generation.html).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository root.
The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and Tau Ceti.
The focused audit checks the graph implication in both endpoint conventions,
the common insertion ratio, global strips and confinement, the surgery handle,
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

The diagram has 287 milestones and 550 dependency arrows. Clicking a milestone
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
