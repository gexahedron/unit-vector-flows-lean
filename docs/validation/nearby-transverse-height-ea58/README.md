# One nearby transverse height for all end pairs

[Source 4d610faa2](https://github.com/gexahedron/unit-vector-flows-lean/commit/4d610faa2c80e57d0c033111a85a83330d893427) in [PR #338](https://github.com/gexahedron/unit-vector-flows-lean/pull/338) treats `vertex-zero--nearby-height`. Compare the [statement at aca60bd05](https://github.com/gexahedron/unit-vector-flows-lean/blob/aca60bd055de58ac4ab2a3aeeefd4d34196d5981/blueprint/index.html#vertex-zero--nearby-height), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4574-L4606) and the [implementation](../../../JainFirst/Pairwise/NearbyTransverseHeight.lean).

## Choosing the height

The uniform endpoint submersion theorem gives an open set $U$ around zero before imposing a size or chord constraint. For any prescribed open set meeting $U$, restrict the parameter manifold to the intersection. For each pair of lower and upper parametrizations, the endpoint difference is transverse in the parameter direction. The union of the exceptional sets supplied by Sard's theorem is null, even for the countable index allowed here. A point of its dense complement lies in the prescribed set.

The lower maps use the incidence order as an index, so a change of parametrization never changes the chosen axes. The upper maps are the actual [ordinary and image end parametrizations](../../../JainFirst/Pairwise/NativeCylindricalEndsSimultaneousImage.lean) for the fixed edge and radius. Changing the reference structure at a fixed height leaves the Hamiltonian and hence its time-one flow unchanged. The theorem quantifies over every reference after the single choice of axes. The consumer check takes one reference per upper index and also derives finiteness of the full chord spaces. With `ref i` set to [the original aligned reference](../../../JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean#L200-L206), these are precisely the two height hypotheses of [the end selector](../../../JainFirst/Unconditional/CylindricalEndData/Selection/Main.lean#L271-L285).

## The same axes satisfy the cardinal bound

The split axes tend to zero with the height amplitude. For every sufficiently small positive amplitude below $\pi$, the split vector therefore belongs to $U$. Intersect the prescribed neighbourhood of that vector with the one from [the full torus count](../../../JainFirst/Pairwise/TorusChordBound.lean). The final theorem returns one vector there, with the torus cardinal bound and transversality for every ordering, end and reference simultaneously. The prescribed neighbourhood can include any open Hamiltonian size restriction containing the split vector.

The subsequent collar, weight, regular end family member and comparison data remain separate choices.

## Verification

Native run `1797040424814697000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/NearbyTransverseHeightAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 10 declarations, including 7 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48915789362, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48915789362/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base aca60bd055de58ac4ab2a3aeeefd4d34196d5981 \
  --contribution ci/lean/contributions/nearby-transverse-height-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
