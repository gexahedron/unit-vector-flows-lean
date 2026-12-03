# unit-vector-flows-lean

**WARNING: everything below is written by a sloppy AI, we sincerely apologize for this.**

The revision 41 additions have passed local source-aware strict Lean replay: 264 selected checks cover all 30 new revision 40/41 sources, all six new audits, including both standalone guards. The complete producer target inventory and combined current aggregate are still being checked; the blueprint header shows this integration state.

Lean formalization of *S²-flows on bridgeless graphs*.

The height-parity node has also passed local strict replay of 129 modules and its exhaustive 159-declaration standard-axiom audit. The [upper retained-main class theorem](JainFirst/Floer/NativeStripUpperDiscMainComponent.lean) is also checked against refreshed current dependencies, with an exhaustive 13-declaration audit; its body, node and neck hypotheses remain explicit. The [actual simultaneous end-image construction](JainFirst/Pairwise/NativeCylindricalEndsSimultaneousImage.lean) also passed strict replay and its exhaustive 41-declaration audit, yielding finite chord sets and same-Hamiltonian native carrier transports.

Revision 41 proves the actual native energy–degree identity, transfers complete local Laurent counts to the entire graph product, and constructs topological translation-quotient charts at every native nonstationary strip. The analytic count work at the all-torus base is confined to the three-sphere vertex problem. Published lower- and upper-disc excision and quantitative complement control are retained, together with a conditional retained-main class theorem for the lower branch.

[Paper (PDF)](paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) · [LaTeX source](paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex) · [Remaining work](leftover_plan.md) · [Interactive blueprint](blueprint/index.html).

**The unconditional Lean proof remains open.** The checked graph endpoint takes `GenericLaurentCountWitnessConstruction`. Symmetric regularity, smooth analytic quotient attachment, bounded-energy finiteness, compactification/gluing, the remaining disc endpoints and proper edge comparisons must still be assembled into the same six witness fields.

## Current constructions

| Construction | Result and precise scope |
| --- | --- |
| Actual native area and degree | The existing integer evaluation computes area divided by `2π` on every closed native labelled class. Actual torus pole degrees agree with the hemisphere area coordinates. [Native area](JainFirst/Pairwise/NativeVertexDegreeArea.lean) |
| Complete first-height support | For `0 < ε < π`, the whole fixed-ended native quotient satisfies `E=2πℓ+C`. Nonnegative energy gives a lower bound; bounded-energy finiteness supplies finite degree fibres. This last finiteness statement remains open. [Height support](JainFirst/Pairwise/NativeHeightDegreeSupport.lean) |
| First-height parity and symmetries | The actual nonlinear derivative has parity `0,1,1,0` on one weight interval fixed after the datum and before all chord pairs and strips. Free reversal cancels complete paired-end counts, and physical factor swap gives complete semilinear transport under the stated support hypotheses. [Parity](JainFirst/Pairwise/TrineHeightParityAcceptance.lean) · [Reversal](JainFirst/Pairwise/NativeHeightCompletedReversal.lean) · [Swap](JainFirst/Pairwise/NativeHeightLaurentSwap.lean) |
| Complete native base product | The exact carrier decomposition and complete insertion weights construct `LaurentStageCounts G ∅` from local support. They derive actual graph support and transfer complete local vanishing. Local regularity and finiteness remain vertex obligations. [Product assembly](JainFirst/Pairwise/GraphNativeLaurentCount.lean) |
| Actual topological phase quotient | A phase is constructed from the actual continuous translation action. Every native orbit has an open chart on its whole nearby phase-zero solution space. Smooth Sobolev/Fredholm compatibility remains separate. [Phase quotient](JainFirst/Native/StripActualPhaseQuotient.lean) |
| Native disc product | The literal sliced native zero set for a moving trine × constant equator maps to the actual marked conformal quotient, with the same trine chart and full closed-disc readback. The constant-equator frame/bounds and exact sliced product operator are proved; full product endpoint assembly remains separate. [Marked product](JainFirst/Floer/RoundDiscProductTrineEquatorNativeMarked.lean) |
| Actual cylindrical kernel | At a zero-H transverse cross-end strip, the nonlinear weighted section, derivative, physical translation kernel and normalized slice are constructed without supplied decay/frame bounds. Fredholmness/onto and family estimates remain separate. [Kernel certificate](JainFirst/Pairwise/CobordismFixedBoundaryActualKernelCertificate.lean) |
| Disc excision and complement control | On the actual lower and upper first-disc subsequences, the entire strip class splits into the explicit filled complement and the positive extracted disc, with exact unit-monomial/Laurent weight multiplication. For each prescribed tolerance, the lower seam and complement have quantitative exterior control on the same witnesses. [Lower weights](JainFirst/Pairwise/NativeGraphBoundaryDiscSplitWeights.lean) · [Upper weights](JainFirst/Pairwise/NativeGraphUpperBoundaryDiscSplitWeights.lean) · [Controlled complement](JainFirst/Floer/NativeStripBoundaryScaleControlledComplement.lean) |
| Conditional lower retained-main class | The lower cut can exceed any prescribed normalized neck threshold. For actual strips with the same full chord paths, rescaled-disc convergence, exact node matching, compact-square convergence away from that node and rectangular-annular neck control give `u_n.class = v.class + disc.class` by an actual labelled homotopy. Deriving these controls on extracted sequences and the other branches/collars remain open. [Large-radius control](JainFirst/Floer/NativeStripBoundaryScaleControlledComplementLargeRadius.lean) · [Main-class theorem](JainFirst/Floer/NativeStripBoundaryDiscMainComponent.lean) |

## Complete counts at the base

If two factors move, translating only one gives a family of distinct product orbits. Hence an isolated product orbit has one moving factor. For fixed ends, the inactive equality and openness conditions depend only on the chosen factor and ends. Each admissible factor contributes its whole local isolated fibre.

The completed inserted weight is a fixed endpoint unit times the local completed weight. A finite union of these summable families gives the entire graph count and its actual degree support. Complete local vanishing gives the zero graph matrix, whose square is then algebraically zero. This transfer needs local Laurent support; it requires no additional graph-scale compactification, index-one or global stationary-isolation theorem.

For the actual graph exponent vector `ν`, the degree is `ℓ=−Σ_e ν_e`, and the complete weight is

```text
w_f(u) T^ℓ(u) = ∏ (f_e T⁻¹)^ν_e(u).
```

The same field-valued character comparisons therefore control coefficients and exponents together in `K((T))`. The generic coefficient involutions fix `T`. Actual local parity, full-carrier shape and the ordinary local square remain necessary to obtain the local zero count.

## Active proof and retained sources

The active blueprint contains exactly **209 nodes and 446 arrows**, the full prerequisite closure of the final proof node. The **234 archived records** preserve results outside that closure; the complete catalogue has **443 records**. Disc endpoints remain live in compactification/gluing, and local isolated/index-one analysis remains live in the vertex count.

The integration retains the 40 upstream source additions through [64febc1](https://github.com/gexahedron/unit-vector-flows-lean/commit/64febc15a53d11497347aca45e38925f5f62ba7a), together with the published six-source [upper-disc package](https://github.com/gexahedron/unit-vector-flows-lean/commit/8139a492e33b397974be057dc487f69ef78372b1) and two-source [controlled-complement package](https://github.com/gexahedron/unit-vector-flows-lean/commit/514d52a913719ea798233ea7be713c3569b3ba82). The four-source [conditional lower main-class package](https://github.com/gexahedron/unit-vector-flows-lean/commit/fa9bafb) is also retained with its explicit geometric controls. Their exact proved scope is recorded in the [remaining-work plan](leftover_plan.md).

## Target and verification scope

The target assigns a real three-vector of norm one to each labelled edge of every finite bridgeless multigraph, with outgoing sum minus incoming sum zero at each vertex. The proved reductions include loops, parallel edges, isolated vertices, empty graphs and disconnected graphs.

[Graph statement](JainFirst/Graph.lean) · [Cubic reduction](JainFirst/Reduction.lean) · [Current endpoint](JainFirst/Pairwise/GenericLaurentEndpoint.lean) · [Revision aggregate](JainFirst/Pairwise/Revision41.lean).

```sh
lake build +JainFirst.Pairwise.Revision40Audit:olean +JainFirst.Pairwise.Revision41Audit:olean
python3 blueprint/build.py
```

The selected audits enumerate originating declarations, including private helpers and generated declarations, and reject axioms outside `propext`, `Classical.choice` and `Quot.sound`. Verification records source/import/toolchain fingerprints and pinned dependencies; matching strict cache entries may be reused. This concerns the selected import closure rather than every historical route.

The 51-page manuscript retains its title, authorship and LaTeX preamble. Its Products argument uses actual isolated fibres and finite Laurent summability. It contains mathematics and literature references; implementation details are recorded separately.

## Parallel formalization

Read [the work-claim file](blueprint/coordination.md) and pull before selecting a proof lane or changing shared aggregate, paper or blueprint files. Preserve newer independent additions. The [remaining-work plan](leftover_plan.md) records the remaining analytic obligations and all six witness fields.
