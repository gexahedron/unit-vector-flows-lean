# Jain’s first conjecture in the first pairwise manuscript

[Grouped blueprint](https://gexahedron.github.io/jain/index_v1_5.html) · [Dependency tree](https://gexahedron.github.io/jain/dependency-tree_v1_5.html) · [PDF](../paper/v1_5_main/s2_flows_bridgeless_graphs_v1_5.pdf) · [TeX](../paper/v1_5_main/s2_flows_bridgeless_graphs_v1_5.tex) · [v1](README_v1.md) · [v2](README.md)

**V1.5 is revision 11 of 1 December 2026.** This is the earliest complete [pairwise manuscript](https://github.com/gexahedron/unit-vector-flows-lean/tree/d04cc112857da654062bed683ca12f93fcda07ac/paper/v2_simplified_main) in the repository. It uses weighted Floer cohomology of pairs over 𝔽₂(t), with a product of equators between the two graph Lagrangians. It avoids the Fukaya category and the mirror functor used in v1.

The [graph theorem](../JainFirst/Unconditional/FinalTheorem/Main.lean) is already proved by v2. Of 566 actions in the v1.5 proof, **300 remain unfinished**. Sections 3 and 5 account for 243 of them. The diagrams break arguments down at different levels of detail, so comparing the editions by node counts alone can misstate the effort needed.

| Proof area | Formalized | Open | Conditional | Unfinished |
| --- | ---: | ---: | ---: | ---: |
| [Graph and weights](https://gexahedron.github.io/jain/index_v1_5.html#area=graph) | 27 | 0 | 0 | 0 |
| [Weighted discs](https://gexahedron.github.io/jain/index_v1_5.html#area=discs) | 7 | 24 | 0 | 24 |
| [Ordinary strips](https://gexahedron.github.io/jain/index_v1_5.html#area=strips) | 5 | 26 | 1 | 27 |
| [Continuation and products](https://gexahedron.github.io/jain/index_v1_5.html#area=invariance) | 7 | 19 | 4 | 23 |
| [Two-ended strips](https://gexahedron.github.io/jain/index_v1_5.html#area=cone) | 9 | 22 | 3 | 25 |
| [Moving boundaries](https://gexahedron.github.io/jain/index_v1_5.html#area=moving) | 4 | 17 | 5 | 22 |
| [Torus and sphere](https://gexahedron.github.io/jain/index_v1_5.html#area=torus) | 24 | 15 | 4 | 19 |
| [Curve surgery](https://gexahedron.github.io/jain/index_v1_5.html#area=handle) | 45 | 0 | 0 | 0 |
| [Edge replacement](https://gexahedron.github.io/jain/index_v1_5.html#area=trace) | 20 | 15 | 0 | 15 |
| [Coincidence indices](https://gexahedron.github.io/jain/index_v1_5.html#area=indices) | 19 | 21 | 1 | 22 |
| [Trine and circles](https://gexahedron.github.io/jain/index_v1_5.html#area=trine) | 18 | 4 | 5 | 9 |
| [Local coordinates](https://gexahedron.github.io/jain/index_v1_5.html#area=chart) | 29 | 6 | 0 | 6 |
| [Local strips](https://gexahedron.github.io/jain/index_v1_5.html#area=arcs) | 7 | 32 | 2 | 34 |
| [Antipodal reversal](https://gexahedron.github.io/jain/index_v1_5.html#area=reversal) | 10 | 25 | 1 | 26 |
| [Vertex differential](https://gexahedron.github.io/jain/index_v1_5.html#area=vanishing) | 3 | 10 | 15 | 25 |
| [Graph branes](https://gexahedron.github.io/jain/index_v1_5.html#area=branes) | 21 | 6 | 1 | 7 |
| [Graph intersection](https://gexahedron.github.io/jain/index_v1_5.html#area=theorem) | 11 | 13 | 3 | 16 |
| **Total** | **266** | **255** | **45** | **300** |

[Formalized](https://gexahedron.github.io/jain/index_v1_5.html#status=proved) records Lean evidence for the stated action. [Open](https://gexahedron.github.io/jain/index_v1_5.html#status=open) marks a proof or construction still needed at this scope. [Conditional](https://gexahedron.github.io/jain/index_v1_5.html#status=conditional) identifies a deduction whose missing inputs are listed in the node. Click a status in the header to browse by area. A node links to its manuscript passage and any available Lean evidence.

## Where to start

The [24 Open actions with formalized inputs](https://gexahedron.github.io/jain/index_v1_5.html#status=inputs-formalized) are included in the 255 Open actions. They have bold outlines. The early steps in the strip theory feed both the vertex and edge arguments.

- **Weighted discs** · [Connect the endpoint path space](https://gexahedron.github.io/jain/index_v1_5.html#weighted-paths) · [Construct the sphere character](https://gexahedron.github.io/jain/index_v1_5.html#weighted-sphere) · [Close the annulus by oriented caps](https://gexahedron.github.io/jain/index_v1_5.html#weighted-caps) · [Compute the minimal Chern number](https://gexahedron.github.io/jain/index_v1_5.html#weighted-chern) · [Establish Maslov parity](https://gexahedron.github.io/jain/index_v1_5.html#weighted-even)
- **Ordinary strips** · [Choose transverse chords](https://gexahedron.github.io/jain/index_v1_5.html#weighted-chords)
- **Two-ended strips** · [Avoid the compact core](https://gexahedron.github.io/jain/index_v1_5.html#cone-clear)
- **Torus and sphere** · [Prove immersion in all dimensions](https://gexahedron.github.io/jain/index_v1_5.html#torus-immersion) · [Prove torus isotropy](https://gexahedron.github.io/jain/index_v1_5.html#torus-isotropic) · [Cap the winding difference](https://gexahedron.github.io/jain/index_v1_5.html#torus-cap) · [Realize the half-index character](https://gexahedron.github.io/jain/index_v1_5.html#torus-character) · [Reverse a relative disc class](https://gexahedron.github.io/jain/index_v1_5.html#torus-reverse)
- **Edge replacement** · [Prove connectedness of Vₑ](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-connected) · [Identify the product ends](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-prod-ends) · [Prove product monotonicity](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-prod-monotone) · [Compute the product minimum](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-prod-minimal) · [Construct the product disc weight](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-prod-weight) · [Extend the chosen isotopy over R](https://gexahedron.github.io/jain/index_v1_5.html#edge-trace-prod-isotopy)
- **Coincidence indices** · [Construct the piecewise cap](https://gexahedron.github.io/jain/index_v1_5.html#trine-cap) · [Isolate holomorphic coincidences](https://gexahedron.github.io/jain/index_v1_5.html#trine-isolated) · [Frame the tangent bundle along u](https://gexahedron.github.io/jain/index_v1_5.html#trine-frame)
- **Trine and circles** · [Prove the intersection is clean](https://gexahedron.github.io/jain/index_v1_5.html#trine-circles)
- **Graph branes** · [Orient the edge stages](https://gexahedron.github.io/jain/index_v1_5.html#assembly-stage-orientable)
- **Graph intersection** · [Connect points in R](https://gexahedron.github.io/jain/index_v1_5.html#assembly-rest-connected)

## What the proof still needs

- **§3 has 121 unfinished actions.** Build the weighted differential on the selected pair, establish its [square](https://gexahedron.github.io/jain/index_v1_5.html#weighted-square), prove [continuation invariance](https://gexahedron.github.io/jain/index_v1_5.html#weighted-continuation) and control the moving planar tests for [Proposition 3.1](https://gexahedron.github.io/jain/index_v1_5.html#cone-vanish). The triangular linear algebra is available. The comparison with the actual end complexes is essential.
- **§4 has 34.** The curve surgery and the Hamiltonian identification have substantial Lean proofs. The remaining work includes [torus cancellation in each winding sector](https://gexahedron.github.io/jain/index_v1_5.html#torus-parity), connectedness of the completed trace and [edge replacement with an arbitrary remaining brane](https://gexahedron.github.io/jain/index_v1_5.html#edge-replace).
- **§5 has 122.** Compare capped coincidence indices with homological degrees, then supply the marked disc counts and the [two local arcs](https://gexahedron.github.io/jain/index_v1_5.html#circle-arcs) for the original Hamiltonian H = ε cos q. Later calculations use a different perturbation off the circle. The proof still needs the original winding and continuation identities that force the [four-generator differential](https://gexahedron.github.io/jain/index_v1_5.html#vertex-zero) to vanish.
- **§6 has 23.** Apply these results to the same rational-function weights and reference choices at every stage, from [the initial torus](https://gexahedron.github.io/jain/index_v1_5.html#assembly-base-nonzero) to [nonzero mixed cohomology](https://gexahedron.github.io/jain/index_v1_5.html#assembly-hf). Disjoint supports would give zero cohomology. An [intersection point](https://gexahedron.github.io/jain/index_v1_5.html#assembly-intersection) gives the required graph flow.

## Scope and evidence

The proof follows Theorem 1.1 through §§1–6. It includes the necessary parts of all 15 numbered results. Proposition 3.1 is used with the outgoing and one incoming group zero. For Theorem 6.1 the identity isotopy suffices. Separate consequences and conjectures in §§7–8 lie outside the graph.

The rational circulation can use any binary circulation through each chosen edge. The trace character uses the established integral homology calculation where the argument only needs that character. These choices do not establish stronger assertions about a particular circuit or the fundamental group. The [original milestone records](https://github.com/gexahedron/unit-vector-flows-lean/blob/d04cc112857da654062bed683ca12f93fcda07ac/blueprint/milestones.json) and [pruning notes](pruning/revision11_v1_5.json) preserve the earlier formulations.

The [evidence record](evidence_v1_5.json) binds the status and hypotheses to the reviewed source files. This is a source review using existing declarations and audits. Building the diagram does not compile Lean or rerun axiom checks. The [manuscript references](math-references_v1_5.json) pin the archived PDF and TeX hashes.

Run `python3 blueprint/build.py --v1-5` for this edition or `python3 blueprint/build.py` for all three. Ordinary builds reuse the frozen geometry in both views. The [action registry](milestones_v1_5.json) and [visual panels](layout_areas_v1_5.json) are separate. See the [grouped](layout-audit_v1_5.json) and [tree](tree-layout-audit_v1_5.json) routing checks.
