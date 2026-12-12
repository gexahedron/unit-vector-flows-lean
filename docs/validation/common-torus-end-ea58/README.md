# One regular incoming torus end for every incidence order

[Source e1100acd2](https://github.com/gexahedron/unit-vector-flows-lean/commit/e1100acd2b3fc9998ffb3a331836fb6132f83fac) in [PR #340](https://github.com/gexahedron/unit-vector-flows-lean/pull/340) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/651a262a25fa7486b4ed483cbf2d8b7875a631ec/blueprint/index.html#vertex-zero--common-torus-end) `vertex-zero--common-torus-end`.

## Application to the first edge

In [§6](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4592-L4606) take the finite index set consisting of the original order and each allowed change at a single vertex. Use the same first edge, radius, ε and split member. The [preceding height theorem](../../../JainFirst/Pairwise/NearbyTransverseHeight.lean#L183-L199) supplies a single nearby a. Its conclusion quantifies over every reference datum. At each index i apply it to `originalReference … i`. The [seed](../../../JainFirst/Pairwise/NativeCylindricalOriginalEndSplitData.lean#L201-L206) is definitionally the height datum at that reference. This gives exactly the hypothesis `hEnd` of [common_regular_end_member](../../../JainFirst/Unconditional/CylindricalEndData/Selection/CommonTorusEnd.lean).

The ordinary caps may be any finite list of positive bounds. Include the bounds for all the ordinary stages and the chosen local family. The split member itself does not enter the end perturbation. It can be fixed at the common weight and then used unchanged at every vertex.

## Order of the choices

1. At the original order the lower parametrization has image `G.vertexConstraint`. Endpoint transversality and compactness give finiteness of the full chord set for each index. The physical supports, height and chord starts use the dart labels and are independent of the order.
2. Apply [endTuple_at_height](../../../JainFirst/Unconditional/CylindricalEndData/Selection/Main.lean#L271-L289) separately. Intersect the finitely many neighbourhoods of the common starts, then take one closed collar inside the intersection. Every order now yields a positive bound for this collar. A neighbourhood of zero lies below all these bounds, all the ordinary bounds and one.
3. Choose one `EndFamily` on this collar. The equations for [EndMembers](../../../JainFirst/Unconditional/CylindricalEndData/Interfaces.lean#L204-L220) hold for this very family at each order. For every allowed positive δ, the intersection of the finitely many residual sets meets every positive-radius open ball. Choose p there once.
4. [EndTupleRegular](../../../JainFirst/Unconditional/CylindricalEndData/Selection/Interfaces.lean#L100-L107) quantifies over every stage and all three ends. In particular take the empty stage and k = 1. Its index is (∅, false), so every order has the identical incoming torus datum `Q.data p (∅, false)` on the same full paths. The labelled character and reference caps can be held fixed on this one carrier. The separate comparison of scalar squares still needs the actual compact comparisons.

The [degree argument](../../../blueprint/evidence/support-20261212/README.md) uses precisely this simultaneous choice. Regularity of a parameter chosen independently at each order would leave the common operator unjustified.

## Verification

Native run `1797071702035164000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CylindricalEndData/Selection/CommonTorusEndAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 25 declarations, including 24 private ones, and checks 1 required public signature. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48963937640, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48963937640/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 651a262a25fa7486b4ed483cbf2d8b7875a631ec \
  --contribution ci/lean/contributions/common-torus-end-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5400 --fresh
```
