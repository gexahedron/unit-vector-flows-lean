# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization work for Jain’s first unit-vector-flow conjecture, accompanying
*S²-flows on bridgeless graphs*. The Lean namespace and Lake package retain their
existing names, `JainFirst` and `jain_first`.

**The unconditional proof of `JainFirst.JainFirstConjecture` remains open.**
The repository contains proved ingredients, conditional assembly theorems and
explicit construction obligations. A complete current-source aggregate verification
also remains unfinished; publication of these sources is not a claim of a complete
formal proof.

- [Paper (PDF)](paper/v1_main/s2_flows_bridgeless_graphs.pdf) and
  [LaTeX source](paper/v1_main/s2_flows_bridgeless_graphs.tex).
- [Remaining formalization plan](leftover_plan.md): the single plan for the
  manuscript/literature route, verification, construction gates and final audit.
- [Frozen proof blueprint](blueprint/index.html): 289 milestones and 562 arrows.
  Download/open the HTML locally or serve it as described below; GitHub’s file view
  displays its source. Each popup includes mathematical reading locations and
  public publisher/arXiv references.

## Target

Assign a real Euclidean three-vector of norm one to every labelled edge of an
arbitrary finite bridgeless multigraph, so the outgoing sum minus the incoming sum
at each vertex is zero. The target includes loops, parallel edges, empty graphs,
isolated vertices and disconnected graphs.

[Graph.lean](JainFirst/Graph.lean) defines `JainFirstConjecture` and the flow/intersection
encoding. [Reduction.lean](JainFirst/Reduction.lean) contains the graph reduction.
The geometric intersection conclusion remains an explicit premise of the existing
conditional reduction.

## Formalization status

The graph reductions, compatible weights, substantial local topology and
area/Maslov calculations, explicit disc calculations, selected strip geometry,
and algebraic ingredients are formalized in their stated scopes. The specific
pearl-data mismatch is repaired in the mathematical argument through independent
ordinary pearl data and class-refined PSS. Normalized signed output classes and
selected unary class/count/cap transport have scoped Lean proofs.

The remaining work includes polygon analysis and integer index, full extraction,
compactification and gluing, regular ordinary pearl complexes, counted PSS and
continuation, marked/annular comparisons, counted units, and Smith’s source-model
comparisons. These require actual geometric witnesses and proofs on the same
selected data. They are detailed in [leftover_plan.md](leftover_plan.md).

Useful entry points:

| Component | Source |
| --- | --- |
| Graph target and reduction | [Graph.lean](JainFirst/Graph.lean), [Reduction.lean](JainFirst/Reduction.lean) |
| Graph branes and background | [GraphBranes.lean](JainFirst/GraphBranes.lean) |
| Torus algebra and completion | [EquatorJacobian.lean](JainFirst/EquatorJacobian.lean), [EquatorCompletion.lean](JainFirst/EquatorCompletion.lean) |
| Matrix-factorization and tensor algebra | [MatrixFactorization.lean](JainFirst/MatrixFactorization.lean), [FloerTensor.lean](JainFirst/FloerTensor.lean) |
| Corrected native construction contract | [Witness.lean](JainFirst/Unconditional/Final/Native/Witness.lean) |
| Conditional implication to the graph target | [Adapter.lean](JainFirst/Unconditional/Final/Native/Adapter.lean) |
| Scope and nonvacuity checks | [FinalHonesty.lean](JainFirst/PaperFaithful/FinalHonesty.lean) |

The blueprint’s green nodes describe recorded scoped results. Conditional results
retain their hypotheses, and a standard-only axiom report does not discharge
mathematical premises. The frozen graph is not a percentage-completion metric.

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan), then work from the repository
root. `lean-toolchain` selects Lean 4.36.0; `lake-manifest.json` pins Mathlib and
Tau Ceti. Keep the manifest when reproducing this snapshot.

```sh
lake exe cache get
lake --wfail build
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/Audit.lean
```

These are the commands for verification, not a report that the full current tree
passes them. `JainFirst.lean` is the public aggregate and does not import every
source file. Gate 0 of [the plan](leftover_plan.md#gate-0-reconcile-and-complete-current-source-verification)
requires the intended accepted leaves to be checked as well. The final theorem must
retain the original target and eliminate every open mathematical premise; the
standard baseline axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Blueprint

The checked-in `blueprint/index.html` is self-contained. For a local preview with
its linked Lean sources:

```sh
python3 blueprint/serve.py
```

Open `http://127.0.0.1:8765/blueprint/index.html`. To rebuild the HTML using Python
3.9 or newer:

```sh
python3 blueprint/build.py
```

A normal build needs only the published repository. It preserves the frozen node
inventory, titles, dependencies and layout, checks the included manuscript and
source links, and validates complete citation coverage. It does not run Lean or
require Graphviz, Pandoc, research logs or local copies of external papers.
See [blueprint/README.md](blueprint/README.md) for the update policy and optional
reference-PDF verification.

## Published contents and attribution

The repository contains the current `paper/v1_main` source/PDF, this README,
`leftover_plan.md`, the current blueprint, the `JainFirst` Lean sources and public
aggregate, and the Lake/toolchain files. The Git exclusions leave historical
plans, archives, research logs, local literature, compiled artifacts and earlier
paper variants outside the publication.

[Tau Ceti](https://github.com/TauCetiProject/TauCeti) supplies symplectic and
matrix-factorization infrastructure. The graph reduction and circulation
construction follow the corresponding arguments in
[CDCLean](https://github.com/openai/cdc-lean), using this project’s graph,
coefficient and flow types. The manuscript and blueprint identify the mathematical
literature, including [Smith’s paper](https://doi.org/10.3842/SIGMA.2026.013).
