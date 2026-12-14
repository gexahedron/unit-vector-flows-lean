# Jain’s first conjecture

[Source d88f2321c](https://github.com/gexahedron/unit-vector-flows-lean/commit/d88f2321c291f0e6ff3393016f6b7f801d660a8a) in [PR #541](https://github.com/gexahedron/unit-vector-flows-lean/pull/541) treats [Theorem 1.1 in the blueprint](https://gexahedron.github.io/jain/#target) (the original [action record](https://github.com/gexahedron/unit-vector-flows-lean/blob/e44eaf451c6309bc3873efeb661d58fb6ad6c0ac/blueprint/milestones.json) is `target`).

## Statement

For any finite vertex and edge types, assign a tail and a head to each labelled edge. Assume that whenever an edge crosses a cut, another edge crosses that cut. There is a vector of Euclidean norm one in real three-space for every edge, with outgoing and incoming sums equal at every vertex.

The theorem [`JainFirst.jainFirstConjecture`](../../../JainFirst/Unconditional/FinalTheorem/Main.lean) has type [`JainFirstConjecture.{u,v}`](../../../JainFirst/Graph.lean). The graph may be disconnected, have loops or have vertices of arbitrary degree. Parallel edges have distinct labels. A loop occurs once in each sum. There is no assumption of a count witness, comparison identity, square-zero property or analytic construction.

## Proof

1. [Theorem 6.4](../../../JainFirst/Unconditional/SelectedGraphIntersection/Paper.lean) supplies a point of the intersection for a loopless bridgeless cubic graph. The selected geometric data are constructed inside that proof.
2. [The sphere equivalence](../../../JainFirst/SphereIntersection.lean) reads off the unit flow on that graph.
3. [Cubic reduction](../../../JainFirst/CubicReduction.lean) handles all finite graphs with no bridge in the small universes. It removes loops and uses a cubic expansion. Summing over the expanded vertices gives the original balance law. Reinstating a loop preserves the law.
4. [Relabelling](../../../JainFirst/GraphRelabel.lean) removes the restriction on the universes. Each edge and vertex is transported back along the corresponding finite equivalence.

## Checking the conclusion

The [audit](../../../JainFirst/Unconditional/FinalTheorem/Audit.lean) also checks an expanded statement with separate tail and head functions, the cut condition, vectors in `EuclideanSpace ℝ (Fin 3)`, unit norms and equality of the two finite sums. In addition to auditing every owned declaration, it checks the exact output of `#print axioms JainFirst.jainFirstConjecture`.

The audit also traces references starting at the theorem's proof term. It requires paths to 32 named results, including the moving and compact comparison identities, the retained index-two ends, the six-degree restriction, incidence invariance, the kernel obstruction, the intersection and the graph reduction. This check visits values in a fixed list of modules. It establishes use of those results and makes no claim that every auxiliary lemma in the repository is needed.

```lean
import JainFirst.Unconditional.FinalTheorem.Main

#check JainFirst.jainFirstConjecture
#print axioms JainFirst.jainFirstConjecture
```

This checks the Lean theorem. The comparison between the formal argument and the prose in the [version 2 manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) remains a separate mathematical review.

The first combined run `1797220188851733000` and the fresh run `1797221805133931000` agreed on the theorem signature, the axiom record and all 32 named results. The review verified the digests of 119,701 inherited files. The [verification record](../../jain-validation-20261214.md) gives the scope of the source and transcript checks for the final 53 contributions.

## Verification

Native run `1797221805133931000` checked the proof and its audit in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/FinalTheorem/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) records the single public theorem, its signature and the 32 results reached from its proof. The recursive axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49211188495, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49211188495/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base e44eaf451c6309bc3873efeb661d58fb6ad6c0ac \
  --contribution ci/lean/contributions/jain-first-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
