# Version 2 and the comparison identities

See the [compact base audit](compact-bases-20261213.md) for the exact order of the six fixed members and the evidence for all five graph applications rechecked on 13 December.

The [revised manuscript](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf) gives a proposed proof of [Theorem 1.1](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L465-L477) for every finite bridgeless graph. The [previous audit](strategy-audit-20261212.md) concerned a version that assumed the comparison identities. This revision supplies arguments for those identities. It needs independent mathematical review. The [Lean theorem](../JainFirst/Unconditional/FinalTheorem/Main.lean) now proves the original graph assertion. The [proof guide](jain-current-20261212.md) links each comparison to its use in that proof.

## Where the assumptions were used

For an edge replacement the proof transfers the inclusion $\ker d\subseteq\operatorname{im}d$ through a triangular strip operator. The two diagonal blocks need no square-zero assumption. The moving comparison needs a retraction based at the incoming pair of ends. Compact comparisons need retractions based at the two auxiliary sphere ends and the ordinary torus end. The first torus comparison also has to work with a common auxiliary operator for every ordering used at the vertex.

The following arguments concern the chosen members and the same weight throughout.

| Step | Where to check the argument |
| --- | --- |
| Choose the data | [Regularity](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2389-L2500) fixes the end structures before the comparison members. A single relative perturbation makes the joint family regular at positive finite parameters. The perturbation vanishes at zero and decays at infinity. |
| Compare the indices | [The strip index calculation](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L786-L867) uses Cant’s index theorem. At each junction the complete limiting path and its frame agree. After adjoining the moving collars, the remaining determinant winding computes the closed class difference. |
| Identify all limits | [Extraction and matching](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2678-L2810) retain the principal limits even at concentration points. [Energy and parity](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1115-L1181) then exclude loss in the comparison spaces. [Low indices](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2811-L2858) determine the possible ends. |
| Treat the vertex diagonal | [The three closed forms](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1198-L1253) recover the integer degrees. A minimal disc consumes the full energy. The argument counts broken strips only in the other degrees and needs no disc gluing. |
| Invert the linearizations | [The inverse construction](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1254-L1429) uses one-sided weights on translated components and the original weight at a stationary middle chord. It estimates both operator products. [The frames](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1627-L1682) preserve the boundary planes and phase windows. |
| Account for every end | [Converse gluing, local topology and ordinary strips](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3154-L3307) distinguish membership in a weighted chart from smallness of the weighted norm. A mixed estimate gives uniqueness from small pointwise coordinate values. |
| Read the identities | The [moving and compact counts](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3444-L3507) use the same strips as the existence and coverage arguments. [The first torus comparison](../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L5295-L5428) chooses the common end and the small energy allowance before regular selection. |

The later corollary concerning prescribed edge rotations has an extra comparison hypothesis for the rotated pairs. The graph theorem uses no such rotation data.

## Verification boundary

Both blueprint views use the same 622 action records and 1,553 dependencies. The reading locations, search phrases, PDF page count and manuscript digests were updated against the rebuilt version. All 121 manuscript search phrases occur in the indicated page ranges after normalizing PDF text. The 53 blueprint tests passed. The PDF has 96 pages and all 20 linked margin notes passed structural and native PDFKit selection and link checks. These are document checks. Lean acceptance requires the separate source, axiom and mathematical reviews of each action.
