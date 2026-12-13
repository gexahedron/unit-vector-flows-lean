# The moving homotopy on the triangular complex

[Source 0f3edea64](https://github.com/gexahedron/unit-vector-flows-lean/commit/0f3edea640f3d6ffdbb721e804e69923c02111d4) in [PR #486](https://github.com/gexahedron/unit-vector-flows-lean/pull/486) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/240a22d10132c472ff8c65b441433e3dc31a9e72/blueprint/index.html#continuation-homotopies) `continuation-homotopies`.

## Contract and use

In the [test-curve retract formula](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3446-L3455) the base is the incoming test curve. The goal here is the third equality. It is the `homotopy` field of [ChainRetract](../../../JainFirst/Pairwise/EdgeReplacement.lean#L19-L24) for the cylinder in [RetractedEdgeComparison.sphereUpper](../../../JainFirst/Pairwise/RetractedEdgeComparison.lean#L43-L56). The two chain-map identities have their own proof obligation.

[The theorem](../../../JainFirst/Unconditional/MovingTotalHomotopy/Paper.lean) fixes the graph, missing edge, proper stage, end member, cylindrical window, both moving comparisons, their parameters, one relative parameter and the character over a field of characteristic two. Its regularity hypotheses concern precisely those data. There is one common positive weight below one. This can be imposed when selecting the common weight by intersecting the open interval from `exists_completeCylindricalWeightCap` with the interval from zero to one. The argument never changes the weight of an already chosen trajectory.

The incoming selection is `S₀.inSelect s he b`. Gauge, regularity and compactness arguments use its full paths. In particular `coverage_at_profile` takes this selection as an input so that existence of another regular selection cannot change a quotient or its weight.

## From the one-dimensional space to the identity

1. On the index-zero homotopy fibre the joint regularity gives local interval coordinates for positive lengths. At length zero the stationary chart gives one end on equal input and output and none otherwise. Its weight is one.
2. The area formula with caps, the even index defect and the lower bounds for the levels exhaust the energy. A positive concentration at an omitted point would violate that equality. After removal of stationary levels, a sequence has a convergent subsequence or approaches one of the four kinds of ends.
3. At infinite length the two comparison members have index zero. At a positive finite break there is one index −1 homotopy member and one index-one autonomous orbit. The latter can occur on either side. The two sets of signed labels retain the quotient class even when the observed translation differs from the fixed representative.
4. For the actual corrected maps the two translated windows and the exterior paths give a uniform comparison with the sewn square. Hence the signed class adds and the installed character multiplies. Passing to collared classes with the same middle path gives the corrected index zero by the relative area and index formula.
5. The local charts and uniqueness on the fixed phase give continuity on each late tail. Compact readings and separation of the full chord paths distinguish the labels. Coverage and the subsequence alternatives give the required exhaustion for the weighted cut.

[The cut](../../../JainFirst/Unconditional/MovingTotalHomotopy/CutAll.lean) has a finite disjoint set of labels for each input and output. In [the sum](../../../JainFirst/Unconditional/MovingTotalHomotopy/Ends.lean) the input is a column and the output is a row. The four summands are the diagonal, the product of the two comparison matrices, the differential after the homotopy and the homotopy after the differential. The sum vanishes. Characteristic two moves the diagonal to the other side.

The [change of coordinates](../../../JainFirst/Unconditional/MovingTotalHomotopy/AtProfile.lean) applies to any given intertwining isomorphism for this same retained matrix. The final specialization uses the actual incoming full-chord equivalence and `incoming_indexOne_triangular_identification`. It keeps the sphere and torus diagonal weights and the incoming cross count. The maps and the homotopy are defined by the finite counts in these coordinates. No homotopy, chain-map identity, compactification of a count space, or square-zero identity is assumed.

## Verification

Native run `1797184626718727000` checked 112 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingTotalHomotopy/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 16413 declarations, including 14803 private ones, and checks 253 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49143699114, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49143699114/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 240a22d10132c472ff8c65b441433e3dc31a9e72 \
  --contribution ci/lean/contributions/moving-total-homotopy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
