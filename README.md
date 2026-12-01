# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of *S²-flows on bridgeless graphs*. Revision 16 uses
weighted Floer complexes of pairs over F₂(t). An antipodal symmetry and a
winding-parity count kill the four-generator vertex differential. Product
strips and one cobordism per edge then give the graph intersection.
[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

**The unconditional Lean proof of Jain’s first conjecture remains open.**
The pairwise endpoint proves the graph theorem from the geometric construction
in `JainFirst.Pairwise.WitnessConstruction`. [Lean endpoint](JainFirst/Pairwise.lean) ·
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
| §§3–5 | The three components of a clean-circle cap meet pairwise only at its centre, each with order one. Both oriented caps have weight λ₁λ₂λ₃. The torus weight on the same cap, its path-space holonomy and the generic minimal-disc counts remain open. [Cap calculation](JainFirst/Pairwise/NativeTrineCircleCap.lean) · [Boundary orientation](JainFirst/Pairwise/NativeTrineCircleCapOrientation.lean) · [General periods](JainFirst/Pairwise/NativeTrinePeriods.lean) |
| §4 | The nonpolar circle lift preserves the reduced area form. On the explicit collared handle, the external torus surjects on the fundamental group. Identifying this domain with the full smooth Lagrangian surgery remains open. [Lifted area](JainFirst/Pairwise/NativeEdgeCircleLiftArea.lean) · [Attaching annuli](JainFirst/Pairwise/NativeSurgeryAnnulus.lean) · [Handle topology](JainFirst/Pairwise/NativeSurgeryHandle.lean) |
| §5 | Two symplectic angle charts on each clean circle carry the balanced model arcs into the three spheres, with the correct ends and boundary conditions. The model energy is 2ε. Transporting the ambient Floer data and exhausting the rigid count remain open. [Charts](JainFirst/Pairwise/TrineAmbientChart.lean) · [Sphere-valued arcs](JainFirst/Pairwise/TrineAmbientArcs.lean) · [Second circle](JainFirst/Pairwise/TrineAmbientOtherCircle.lean) |
| §§5–6 | Two continuation columns and two odd-winding entries force the four-generator differential to vanish. The proof works in either endpoint order. The one-active-factor theorem then kills the product matrix. [Vertex counts](JainFirst/Pairwise/VertexCounts.lean) · [Graph assembly](JainFirst/Pairwise.lean) |
| §§3–4, 6 | The exterior Floer equation gives holomorphic planar projection. Common horizontal end data confine all ordinary strips to one fixed rectangle. The two test curves, their moving-boundary comparison and the weighted chain maps remain open. [Projected equation](JainFirst/Pairwise/NativePlanarProjection.lean) · [Fixed rectangle](JainFirst/Pairwise/NativeFloerConfinement.lean) · [Edge comparison](JainFirst/Pairwise/EdgeReplacement.lean) |

Recent native results include Fredholmness and neck identifications for selected
cap operators, residual regularity for the selected polygon family, even
degrees on the selected antidiagonal self-pair, and the disjointness
implication on the selected graph data. The ordinary mixed-pair compactifications
and the cylindrical edge comparison are still required. [Native cap operators](JainFirst/Unconditional/Polygon/Caps/SelectedCapFredholm.lean) ·
[Selected regularity](JainFirst/Unconditional/Polygon/Regular/Node.lean) ·
[Edge degree](JainFirst/Unconditional/Polygon/Spec/EdgeDegree/SelectedEdgeDegree.lean) ·
[Selected intersection](JainFirst/Unconditional/Final/SelectedIntersection.lean).

## Earlier torus-generation proof

Revision 6 gives a more general intersection theorem through finite jets,
torus generation and matrix comparison. Its conditional Lean endpoint is
`JainFirst.Simplified.jainFirstConjecture_of_witnesses`. [Revision 6 paper](paper/v2_simplified_main/torus_generation_route.pdf) ·
[Finite-jet supplement](paper/v2_simplified_main/finite_jet_generation.pdf) ·
[Revision 6 blueprint and proof status](blueprint/torus_generation.html).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository root.
The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and Tau Ceti.
The focused audit checks the exact graph implication in both endpoint conventions,
the oriented cap weights, the ambient chart identities, the handle loop theorem,
and the fixed planar window.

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

The diagram has 244 milestones and 462 dependency arrows. Clicking a milestone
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
