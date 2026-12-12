# Uniform error of a corrected splice

[Source acfbe6076](https://github.com/gexahedron/unit-vector-flows-lean/commit/acfbe6076e8d0d231989a9a8d25acd40f961c2ba) in [PR #335](https://github.com/gexahedron/unit-vector-flows-lean/pull/335) treats `continuation--splice-distance`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#continuation--splice-distance), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2631-L2648) and the [implementation](../../../JainFirst/Floer/SpliceDistance.lean).

## Original estimate

The input is a pair of arbitrary continuous compactified strips. At the positive end of the left strip and the negative end of the right strip the values agree at every transverse time. Both distances from the cut to the respective centres tend to infinity. There is no assumption of a symmetric cut or of a converging sequence of centres.

The proof derives uniform control on the time-dependent chart from continuity at the compact graph of the chord. The inverse needs continuity only at the zero section. In the fixed-width band, the two tails are uniformly close to this same chord. The triangle inequality and the common bound for the two scalar coefficients put the sum inside any prescribed coordinate ball. The band estimate therefore holds on either side, including at the cut. Off the band the preglue is exactly the corresponding translated profile. Uniform closeness to the preglue is required of the final physical map, with any relative shear included.

The theorem `half_strip_limits` supplies simultaneous pointwise inequalities. The proof of `splice_distance` explicitly bounds the two nonempty sets of distances on a tail before using their real suprema. This rules out a spurious zero from an unbounded set. The consumer example spells out both suprema on compact squares and takes chart continuity along the chord as input. The result uses neither uniqueness of a limiting profile nor any derivative bounds on a correcting family.

## Verification

Native run `1797035945519145000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Floer/SpliceDistanceAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 32 declarations, including 6 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of both required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48907449179, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48907449179/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/splice-distance-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
