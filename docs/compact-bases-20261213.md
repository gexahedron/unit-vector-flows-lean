# Which three compact comparisons enter v2?

The [compact identities](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3480-L3505) and [edge replacement](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4449-L4491) specify the bases. The argument starts with the inclusion for the ordinary sphere complex and ends with the inclusion for the ordinary torus complex. The outgoing step includes the Hamiltonian identification of its ordinary middle datum.

Take a proper stage `s` and an edge `e ∉ s`. The [definition of edgeStage](../JainFirst/Pairwise/EdgeStageCore.lean#L15-L20) places an equatorial torus on an edge outside the stage and an antidiagonal sphere on an edge inside it. Consequently [endIndex](../JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean#L267-L268) has incoming torus at 1 and incoming sphere at 2. Its value at 0 is the outgoing sphere.

| Base complex | Outer datum | Middle datum | Families in the previous Lean notation | Fixed parameters | Relative coordinate |
|---|---|---|---|---|---|
| Incoming sphere U | Auxiliary end 2 | Ordinary stage with e inserted | RW, IW | bt′, bt | c.1 |
| Outgoing sphere O | Auxiliary end 0 | Hamiltonian image | RO, IO | bo, bo′ | c.2.1 |
| Ordinary torus T | Ordinary stage s | Auxiliary end 1 | IU, RU | bu′, bu | c.2.2 |

The family names in this table refer to the **types** of the arguments in [Three.lean](../JainFirst/Unconditional/CompactCompositionFrames/Three.lean#L56-L73). The old names can be misleading. Following the source and target of each map determines the required order. The six fixed members stay in place. The relative tuple must be chosen simultaneously for the corrected problems. Regularity of a composed homotopy in one direction does not imply regularity for its reversal.

## Evidence review on 13 December 2026

At [be003da94](https://github.com/gexahedron/unit-vector-flows-lean/commit/be003da94284e388121b7a70cfbd642357ff3a7f) five graph applications used auxiliary end 1 and the ordinary stage with e inserted as their outer bases. Their earlier compilation records remain valid for the statements they checked. The active blueprint reopened the following applications pending verification on the bases in the table.

| Action | Earlier specialization |
|---|---|
| Parameter regularity | [CompactSelected](../JainFirst/Unconditional/RelativeParameterRegularity/CompactSelected.lean) |
| Small energy | [Small-energy graph](../JainFirst/Unconditional/CompactHomotopySmallEnergy/Graph.lean) |
| Passage to the limit | [Equation passage](../JainFirst/Unconditional/CompactHomotopyEquationPassage/Graph.lean) |
| Composition frames | [Frame families](../JainFirst/Unconditional/CompactCompositionFrames/Three.lean) |
| Composition inverse | [Uniform inverse](../JainFirst/Unconditional/CompactCompositionInverse/Three.lean) |

The [identity-face applications](../JainFirst/Unconditional/RelativeIdentityRegularity/CompactGraph.lean#L107-L163) quantify over the end index and the ordinary stage. The [preglue estimate](../JainFirst/Unconditional/CompactCompositionError/Rigid.lean) accepts an arbitrary triple of based round trips. The [coefficient estimate](../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactApplication.lean) accepts the directed pair and parameter as inputs. Those statements apply with the substitutions above.

The preglue and coefficient estimates both have parameter regularity as an input in the active graph. Their applications are marked Conditional until the relative tuple on the three bases has been checked. The estimates themselves require no change.

This correction concerns the Lean applications. The v2 theorem, the analytic argument in the manuscript, the statements of the five actions and their dependencies are unchanged. See the [reading guide](v2-comparisons-20261212.md) for the other parts of the proof.
