# Manuscript correspondence review: compact path arcs

## Scope and inspected sources

Review date: 2026-12-10.
Action: `generic-topology--compact-path-arcs`.

The inspected manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` at commit `7b05268ca89dee15bca3cdb50bf291eb5e98108c` (the main ref supplied for this review). Its exact Git blob is `989aa144cb30cfc23a40119ad34f10212b403f1c`. The text has 3,539 lines including the terminal empty line.

Immutable manuscript reference:
https://github.com/gexahedron/unit-vector-flows-lean/blob/7b05268ca89dee15bca3cdb50bf291eb5e98108c/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex

The reviewed implementation is `JainFirst/Topology/CompactPathArcs.lean` at commit `e726fc385c0c24426f346e257aae10098350458e`, SHA-256 `77e9184b0056cb517e7d6577ff19fa0f12b166140379d86a4950a39b5ede09ff`. The principal exact-consumer theorem is `JainFirst.Topology.CompactPathArcs.exists_continuous_injective_arc_Icc_of_locallyReal`.

## Finding

The completed compact-path arc theorem is compatible with the manuscript's stated collar requirement. There is no requirement in the inspected TeX that the extracted compact arc equal the entire old path image, and no requirement that an old-time selector for a new collar parameter be continuous. No manuscript repair is required for this arc step.

The current TeX does not spell out a compact-path arc-extraction lemma, last-visit construction, proper-ray construction, cofinal-tail statement, or old-time selector. The detailed route introduced in the blueprint by PR #247 should therefore not be described as already written out in the manuscript. The manuscript states the downstream collar conclusion at a higher level.

## Exact manuscript anchors

| Anchor | Inspected paragraph | Required conclusion and correspondence |
|---|---|---|
| Section `sec:intersection`, “Weighted Floer cohomology of pairs”, immediately before equation `eq:pair-square` | Lines 785–801: the fixed-end, fixed-class strip compactification and its boundary identity | The collars must extend the original moduli-space topology to a compact one-dimensional topological manifold with boundary. No particular original physical gluing parameter is required to be injective. An eventual collar constructed inside the original recovery image is compatible with this stated conclusion. |
| Paragraph “Fixed-index energy bounds”, following `eq:finite-strip-count` and using `eq:relative-index-area` and `eq:fixed-index-energy` | Lines 834–841: the recovered disc-face strip `u_epsilon:z->z` | The physical recovery has index two and energy `2*pi` on the same interval on which its labelled class is the attached disc class. Arc extraction does not establish, alter, or replace these analytic/class requirements. |
| Paragraph “Compatible weights for strips”, before `eq:pair-weight` | Lines 663–680: longitudinal reparametrization of the compactified strip square | The continuous map `r:[0,1]->[0,1]` reparametrizes the source of one strip and fixes its two ends. This is different from a pointwise selector from a new collar coordinate to the original physical gluing parameter. The paragraph must not be used to infer continuity or smoothness of that selector. |
| Subsection `subsec:cobordism`, “The two-ended strip argument”, proof of `prop:cone` | Lines 1437–1449: the concluding continuation and chain-homotopy argument | Compactness up to breaking and gluing produce the finite boundary identities. No full-old-image equality or continuous old-time readback is specified at the compact-arc step. |

The later injectivity statements near geometric “collars” concern explicit Lagrangian embeddings, not injectivity of the moduli-space recovery curve in its physical gluing parameter.

## What this contribution establishes

For a continuous map from an arbitrary nondegenerate closed real interval into a Hausdorff space locally modelled on open real subsets, with distinct ordered endpoint values, the proof constructs a continuous injective unit-interval map with those same ordered endpoints. Its image is contained in the original path image.

The proof uses real-chart intermediate value arguments, finite subdivision subordinate to chart neighbourhoods, and last intersections of compact arcs to remove loops from finite concatenations. It does not assume the requested injective arc or classify one-dimensional manifolds.

The implementation also accepts the existing native local-real format: every point has an open neighbourhood whose subtype admits an open embedding into the real line. The adapter constructs an open partial chart from that same neighbourhood and infers subtype nonemptiness from the supplied point; it adds no global nonemptiness premise.

## Boundary of the result

This contribution proves contained compact arcs. It does not prove a proper ray, equality of cofinal tails, continuity of an old-time selector, a decay rate after changing the parameter, native collar coverage, physical recovery estimates, or the full compactified moduli-space construction. Those are separate obligations. No proper-ray theorem is assumed in the arc proof.

A later integration check at main `f37fedbbbe9adba7ea94f8600dd733dfc5bef659` found the identical TeX Git blob `989aa144cb30cfc23a40119ad34f10212b403f1c`; the manuscript text reviewed above is unchanged.

This review assesses correspondence of the inspected manuscript and the exact theorem. Standard fresh-gate evidence, independent acceptance, and metadata publication are recorded separately.
