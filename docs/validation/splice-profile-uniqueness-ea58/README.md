# Uniqueness of two ordered limiting profiles

[Source 056c3fe23](https://github.com/gexahedron/unit-vector-flows-lean/commit/056c3fe2315438522c99aaa1ae7fe1d239ea7036) in [PR #336](https://github.com/gexahedron/unit-vector-flows-lean/pull/336) treats `continuation--profile-uniqueness`. Compare the [statement at 33900feda](https://github.com/gexahedron/unit-vector-flows-lean/blob/33900fedaaddc991e997a8c1500db3a1de22aec1/blueprint/index.html#continuation--profile-uniqueness), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2650-L2667) and the [implementation](../../../JainFirst/Floer/SpliceProfileUniqueness.lean).

## Same sequence and ordered profiles

Each description has a matched full path, two diverging gaps and the simultaneous inequalities of [the splice estimate](../../../JainFirst/Floer/SpliceDistance.lean). The cuts and the intermediate paths may initially differ. The two descriptions read the very same physical sequence. There is no assumption of uniform derivative convergence or of bounded relative shifts.

A left-profile test can be made at any position whose distance to the right centre diverges on its left. If this crosses the second cut, both component tails there are close to its common chord. The proof for a right-profile test uses the other end. This argument works even if the second cut lies between two test points. The resulting limits hold for each real length and each transverse time.

For a prescribed centre the relative shift is zero. For a varying free profile, choose a test value different from the other positive end at that time, then one different from its negative end. The limits at these test values give upper and lower bounds on the **same** shift sequence. A single converging subsequence works at every test point. Equality on finite lengths determines the compact squares, including their end paths. The translation sign is the one in `compactStripShift_finite`. Reading the free component on opposite sides of one fixed centre contradicts the shift bound.

The consumer example uses centre zero and writes the two simultaneous inequalities explicitly. It reads back both the intermediate path and the translated finite lengths. This uniqueness theorem concerns two descriptions already obtained. The existence and coverage of the gluing families are separate problems.

## Verification

Native run `1797036617209932000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Floer/SpliceProfileUniquenessAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 33 declarations, including 17 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48908837498, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48908837498/attempts/1) tracks the hosted replay. The evidence here uses the completed native checks.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 33900fedaaddc991e997a8c1500db3a1de22aec1 \
  --contribution ci/lean/contributions/splice-profile-uniqueness-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 7800 --fresh
```
