# The ordered outgoing pair on the physical compact target

[Source 7cf73deb4](https://github.com/gexahedron/unit-vector-flows-lean/commit/7cf73deb4fec1997833b84975fcf78dfd495a26c) in [PR #353](https://github.com/gexahedron/unit-vector-flows-lean/pull/353) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/5600752944a2572ba2f74c663ef7316517a56e1c/blueprint/index.html#cylindrical-comparison--identify-end-complexes) `cylindrical-comparison--identify-end-complexes`.

## Which pair occurs in the comparison

Fix the original ordinary sphere member P at the stage obtained by inserting e into s. Fix the end family Q, the already selected parameter p and i = endIndex e s 0 = (insert e s, true). Put C = Q.data p i. The [compact end carrier](../../../JainFirst/Unconditional/ContinuationEndpointCompactness/FixedCompactSelected.lean#L43-L52) uses the graph vertex constraint as lower boundary and [the outgoing trace support](../../../JainFirst/Pairwise/NativeCylindricalEndCoefficients.lean#L45-L75) as upper boundary. The latter is the image of the inserted stage under the edge homeomorphism. It includes both poles and keeps all other dart constraints.

There are two changes of coordinates in the [outgoing comparison](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3696-L3711). The instruction to transport the lower Lagrangian concerns the final frame. By itself that change would leave the ordinary upper boundary unchanged. In physical coordinates first apply the [edge isotopy](../../../JainFirst/Pairwise/OutgoingEdgeHamiltonian.lean). It starts at the identity, so the lower vertex constraint stays fixed. At time one its image of the ordinary upper boundary is the required outgoing trace. Only then, if using final coordinates, apply the same time-to-final flow of C on both sides. At time zero it moves the lower Lagrangian by the time-one flow of C. At time one it acts as the identity. The two formulas give the required pairs in their respective frames.

## Exact application

1. [edgeLift_homotopy](../../../JainFirst/Pairwise/OutgoingEdgeHamiltonian.lean#L167) identifies the Hamiltonian flow on the whole product at every time. It rotates the two darts of e and applies the inverse shear. The other darts are fixed. [outgoing_ordered_pair](../../../JainFirst/Pairwise/OutgoingPhysicalPair.lean#L69) gives equality of the ordered images with the physical pair above. The audit also checks the equality against the explicit smoothed sphere support.
2. Write Φ for this flow, A for its Hamiltonian datum. The transported member B has Hamiltonian A + P ∘ Φ⁻¹ in the moving coordinates and the transported complex structure. [outgoing_physical_pair](../../../JainFirst/Pairwise/OutgoingPhysicalPair.lean#L82) supplies this deterministic transport with the pulled-back upper brane character. Its chord correspondence uses every time on the original path. Its strip correspondence preserves energy, commutes with translation, and identifies the isolated fibres. Apply [the compact family constructor](../../../JainFirst/Unconditional/ContinuationData/CompactPairs.lean#L91) to B and C in each direction and retain the chosen members. The boundary equality depends only on the common physical supports.
3. [outgoing_selected_frame](../../../JainFirst/Pairwise/OutgoingSelectedFrame.lean#L74) uses the Hamiltonian equality of Q at the held parameter to identify the resulting lower support with the prescribed seed image. This uses no identity between the Hamiltonians of B and C.
4. [outgoing_graph_exponents_with_representatives](../../../JainFirst/Pairwise/OutgoingSelectedFrame.lean#L111) works with the actual graph-labelled evaluations. For the same generator bijection r and quotient homeomorphism m it gives the representative v with v(s,t) = Φₜ(u(s,t)), and one integral gauge g for every orbit. With the negative-degree convention the exponent difference is g(input) − g(output). The representative can be used directly for any further calculation in the held frame. The original quotient-only statement follows by forgetting this witness.

This settles the physical pair in the active statement. The autonomous continuation weights, the chain identities and the based homotopies have their own statements. No agreement of counts for independently chosen perturbations is assumed.

## Verification

Native run `1797072664776495000` checked 10 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/OutgoingPhysicalPairAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 257 declarations, including 180 private ones, and checks 62 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48965376271, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48965376271/attempts/1) passed the fresh checks. Its [checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48965376271/artifacts/16612949921) comes from the hosted merge at `e7135d785a40b03b548d8a3ce8cbe55b1a62d1c5`. All ten root source hashes and all 257 axiom rows agree with the Mac run. No owned root failed. The earlier [source 697eb2b09](https://github.com/gexahedron/unit-vector-flows-lean/commit/697eb2b0934b40ec1120452297d01c1800d6e549) had a successful [incremental replay 48932260588/1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48932260588/attempts/1) with a [checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48932260588/artifacts/16609291208). The present proof additionally exports the quotient representative for the graph gauge.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 5600752944a2572ba2f74c663ef7316517a56e1c \
  --contribution ci/lean/contributions/outgoing-physical-boundaries-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
