# Cutting off weighted ends

[Source commit dc8b098ba](https://github.com/gexahedron/unit-vector-flows-lean/commit/dc8b098baf7258b91cfd5b1b6747d25ee4ef633f) in [PR #330](https://github.com/gexahedron/unit-vector-flows-lean/pull/330) proves `generic-topology--cut-weighted-ends`. The [theorem](../../../JainFirst/Topology/CutWeightedEnds.lean) applies to the original unbroken space, as in the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2867-L2907).

## Review of the hypotheses

The contract at [9f96d2d75](https://github.com/gexahedron/unit-vector-flows-lean/commit/9f96d2d759052550e9299ee46d943469e42ba09a) requires Hausdorffness, second countability and open real charts. The coefficients form a commutative ring of characteristic two. The theorem takes a locally constant weight and gives the ring the discrete topology for the parity argument. The finite end set may be empty.

For each end the input is one continuous curve escaping every compact set, with the specified eventual weight. Different ends may have different separation thresholds for each pair. The extraction alternative uses a single subsequence and a single end for all prescribed tails. There is no injectivity assumption. The [compiled contract check](../../../JainFirst/Topology/CutWeightedEndsAudit.lean) uses ordinary charts and closed tails on the original half-line. The strict-tail version follows by increasing the requested old time by one.

## The cut and its boundary

1. Apply [the proper ray theorem](../../../JainFirst/Topology/ProperRay.lean) once to each given curve. Its selected times tend to infinity. Exact equality of strict tail images transfers the weight and separation estimates to a common integer $n$.
2. Remove only the part strictly beyond $n+1$ on each ray. These open images leave a closed subset. A sequence there cannot eventually enter the old tail corresponding to a removed image. Hence its original subsequence alternative gives sequential compactness, and second countability gives compactness.
3. On the preceding open tail the remaining coordinate interval is exactly $(n,n+1]$. Reversing the coordinate gives a chart on $[0,1)$ at the cut point. At all other points avoid the finite union of closed late tails and restrict an original real chart. Properness supplies closedness. The disjoint open tails make the cut points distinct.
4. The resulting half-line atlas has precisely these cut points as boundary. Apply [weighted boundary parity](../../../JainFirst/Pairwise/NativeCylindricalWeightBoundaryParity.lean) to the restricted weight and use its value at each cut.

This proves the generic formula used by the local height diagonal, the moving homotopy and the cylindrical and compact chain maps. The specific moduli spaces still need their own geometric hypotheses and count identities.

## Evidence review

Both owned roots passed fresh warning-as-error elaboration. The [transcript](audit.txt) gives the public type and recursive axioms for all fifteen originating declarations, fourteen private. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the plan with the committed sources and manifest, verified compiler, input, log and output hashes and checked the audit's use of the freshly built implementation. The [receipt](checked.json) records these fingerprints.

The native dependency build `1797032004053448000` compiled all 31 project imports. I compared the transitive source list for the audit with the successful Lake build log and checked each file against the source commit. The only other two modules in that closure are the two fresh roots. [Linux run 48900182795, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48900182795/attempts/1) tracks the separate hosted replay and its portable checkpoint. This review uses the completed native checks.

Reproduce with the [shared build procedure](../../build-cache.md) at the source commit.

```sh
python3 tools/lean/local_ci.py plan --base 9f96d2d759052550e9299ee46d943469e42ba09a \
  --contribution ci/lean/contributions/cut-weighted-ends-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --fresh
```
