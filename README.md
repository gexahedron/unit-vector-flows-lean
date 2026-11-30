# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

Lean formalization of the proof in *S²-flows on bridgeless graphs*. The current v2
manuscript uses the quantum algebra as the torus coefficient ring, a mirror
functor on the critical torus, and three forward comparison caps on the trine. [Simplified paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) ·
[LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) ·
[First version](paper/v1_main/s2_flows_bridgeless_graphs.pdf).

**The unconditional Lean proof of `JainFirst.JainFirstConjecture` remains open.**
The simplified formalization proves that the original graph theorem follows from
the geometric witnesses specified in `JainFirst.Simplified.WitnessConstruction`.
The [remaining plan](leftover_plan.md) and [interactive blueprint](blueprint/index.html)
identify the outstanding constructions.

## Target

Assign a real Euclidean three-vector of norm one to each labelled edge of a finite
bridgeless multigraph, with outgoing sum minus incoming sum zero at every vertex.
The statement includes loops, parallel edges, isolated vertices, empty graphs and
disconnected graphs. [Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean).

## The simplified proof in Lean

| Manuscript step | What Lean supplies |
| --- | --- |
| §3.1 | A nonzero endomorphism idempotent survives each regular Laurent reduction. Vanishing of a mixed corner descends, while a rank-one map detects it at the residue field. [Laurent corner theorem](JainFirst/LaurentProjectionTheorem.lean) · [Residue calculation](JainFirst/LaurentResidueCorner.lean) |
| §3.2, closed–open | The subset-indexed differential vanishes over the quantum algebra A, and its homology has one basis vector per subset. Multiplicativity and the pole counts give F(a) = a·F(1). A nonzero residue coordinate of the unit proves injectivity of the actual marked map. [Finite torus counts](JainFirst/PaperFaithful/FiniteTorusCounts.lean) |
| §3.2, generation and comparison | Smith’s finite-quotient transfer gives retracts of torus twists. The one-object comparison preserves composition, so the Laurent corner gives a nonzero morphism between the graph branes. [Smith transfer](JainFirst/PaperFaithful/FiniteSmithGeneration.lean) · [Retract comparison](JainFirst/TorusLaurentComparison.lean) |
| §§4.1–4.2 | The first positive unary fibre has one point per disc type and the middle fibre has two. Their weighted sums vanish. The three forward-cap identities give three cycles, and a linear functional detects an even cycle for any fourth differential column. [Relative classes](JainFirst/TrineSphereRestriction.lean) · [Selected forward caps](JainFirst/Unconditional/PSS/SelectedForwardCaps.lean) |
| §5 | The polynomial circulation gives graph weights over the single field F₂(θ). The native geometry uses the revision’s finite-extension alternative. Both constructions handle loops and parallel edges. [Polynomial graph construction](JainFirst/GraphPolynomialFlow.lean) · [Native square weights](JainFirst/SquareGraphWeights.lean) |

The remaining witnesses include realizing the incidence fibres and three cap
identities on the native graph data, identifying split product counts, and
constructing the marked torus and Smith comparisons. The one-object functor
also needs the relabelling of its finite twists and their composition-preserving
matrix totalizations. [Remaining constructions](leftover_plan.md).

## Lean setup and checks

Install [elan](https://github.com/leanprover/elan) and work from the repository
root. The toolchain selects Lean 4.36.0, and the Lake manifest pins Mathlib and
Tau Ceti. The focused v2 checks are

```sh
lake exe cache get
lake --wfail build +JainFirst.Simplified:olean
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/SimplifiedAudit.lean
```

For the public aggregate and its broader audit, run

```sh
lake --wfail build
lake env lean -j 1 -M4096 -DwarningAsError=true JainFirst/Audit.lean
```

Full current-source verification of the aggregate and its separately checked
leaves is tracked in [Gate 0](leftover_plan.md#gate-0-verify-the-conditional-theorem).
The focused audit checks the exact conditional statement and 87 declarations against
the standard axiom baseline of `propext`, `Classical.choice` and `Quot.sound`.
[Focused audit](JainFirst/SimplifiedAudit.lean).

## Blueprint

The self-contained diagram has 221 milestones and 426 arrows. Open it locally
or serve it with its linked Lean sources. [Interactive diagram](blueprint/index.html) ·
[Rebuild and reference checks](blueprint/README.md).

```sh
python3 blueprint/build.py
python3 blueprint/serve.py
```

The local address is `http://127.0.0.1:8765/blueprint/index.html`.
The builder checks the frozen graph, manuscript fingerprints and citation coverage.

## Attribution

Tau Ceti supplies symplectic and matrix-factorization infrastructure. The graph
reduction and circulation construction follow CDCLean in this project's graph
and coefficient types. The manuscript and blueprint give the mathematical
references for each proof step. [Tau Ceti](https://github.com/TauCetiProject/TauCeti) ·
[CDCLean](https://github.com/openai/cdc-lean) · [Smith’s paper](https://doi.org/10.3842/SIGMA.2026.013).
