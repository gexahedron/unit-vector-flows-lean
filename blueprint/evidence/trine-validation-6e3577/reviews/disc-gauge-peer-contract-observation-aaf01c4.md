# Disc-gauge contract observation on the refreshed main baseline

This is a bounded source and manuscript-scope observation by root, made while
the three trine packages await their own acceptance gates. It is not a new
acceptance review of the peer's compiler evidence. No peer source, contract,
status or manuscript was changed.

The compared immutable baselines are
`ed7334d047a4842a17edac0e66e03afd1fc0381c` and
`aaf01c43ca63b21e95af8a01821eac88ffa60331`. The refreshed baseline preserves
the peer's change to the assumptions text of
`ordinary-low-dimensional-compactification--disc-gauge-clauses`.

## Finding

The clarification does **not narrow the unchanged recorded statement**. That
statement already specified a unary main component, a single disc child, node
flags `(q, 1)`, the named level and boundary-window gauges, positive window
scales tending to zero, and convergence of the window centres relative to the
root translation. Its title and dependency list are unchanged too. Reading
only the older, shorter assumptions paragraph would obscure these conditions.

The newer assumptions explain their precise coordinate meaning. The disc mark
is `1`; the window centre is the image of `-1`; in strip coordinates the centre
condition is `sigma_m - c_m -> s`. Validity determines the parent component and
the boundary label. The theorem `gaugeClauses_discBuilding` in `Main.lean`
uses exactly those hypotheses and concludes the domain, node-collapse, landing,
breaking-collapse, external-end and side clauses. It assumes no analytic map
convergence in order to prove these gauge clauses.

The separate `parametrizedConverges_discBuilding` in `ConsumerFit.lean`
assembles full convergence only when the map, smooth, equation, energy and
class clauses are supplied for those same gauges. Those hypotheses remain
explicit in its type. This assembly is not a construction of a bubble, proof
of full compactness, or proof that those five analytic clauses always hold.

## Relation to the manuscript and the remaining construction

The manuscript's Section 3 treats minimal discs with a boundary marked point
and uses them in compactified one-dimensional moduli spaces. The native
statement chooses a normalized representative for its coordinate calculation.
One must still connect actual boundary faces and their normalized
representatives to valid native buildings. On the refreshed baseline that is
explicitly the still-open action
`ordinary-low-dimensional-compactification--disc-face-buildings`: its statement
requires the marked representative to be normalized to `1`, proves validity,
and asks for independence of the representative, root domain and attachment
point, with the correct integral class.

Thus this observation finds no manuscript contradiction and no newly hidden
normalization obligation. It does not certify the remaining building action.
The three trine original contracts and dependency edges were preserved during
the same refresh; this peer wording change does not alter their source proofs.

## Sources

- [Pinned blueprint statements](https://github.com/gexahedron/unit-vector-flows-lean/blob/aaf01c43ca63b21e95af8a01821eac88ffa60331/blueprint/milestones.json).
- [Gauge theorem](https://github.com/gexahedron/unit-vector-flows-lean/blob/aaf01c43ca63b21e95af8a01821eac88ffa60331/JainFirst/Unconditional/DiscGaugeClauses/Main.lean).
- [Same-gauge assembly](https://github.com/gexahedron/unit-vector-flows-lean/blob/aaf01c43ca63b21e95af8a01821eac88ffa60331/JainFirst/Unconditional/DiscGaugeClauses/ConsumerFit.lean).
- [Manuscript, Section 3](https://github.com/gexahedron/unit-vector-flows-lean/blob/aaf01c43ca63b21e95af8a01821eac88ffa60331/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex).
- Exact old/new assumptions: `peerContractChangesAlreadyOnPinnedMain` in the
  authenticated baseline materialization's `payload-preflight.json`.
