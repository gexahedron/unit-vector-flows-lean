# A simultaneous relative parameter on the three bases of the compact identities

[Source 71ee974cc](https://github.com/gexahedron/unit-vector-flows-lean/commit/71ee974cce5f3f0ece9203f5928f5fcaa8cc9e52) in [PR #441](https://github.com/gexahedron/unit-vector-flows-lean/pull/441) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/9401e44149a756b65301133cddbd3caa481250dd/blueprint/index.html#compact-comparisons--parameter-regularity) `compact-comparisons--parameter-regularity`.

## Application to v2

The [base audit](../../compact-bases-20261213.md) traces the entire order from the stage definition. In the first trip the ordinary sphere is in the middle. In the second the intermediate datum is the Hamiltonian image. In the last the auxiliary incoming torus is in the middle. In all three rows the lower brane is the original vertex constraint.

[The selection theorem](../../../JainFirst/Validation/OriginalCompactPaperRegularParameter.lean) accepts the already fixed six families and their parameters on a finite list of proper stages. It applies the sphere residual theorem at ends 2 and 0, and the torus residual theorem at the ordinary stage before insertion. The intersection gives a single tuple in any prescribed positive ball. The result ranges over every nonnegative neck, every full outer chord pair and every native strip at that neck. The parameter is fixed when taking the state-plus-neck derivative. The original state regularity on the identity face and joint regularity at positive length enter the [fibre condition](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactResidual.lean#L63-L78).

[The joint selection](../../../JainFirst/Validation/OriginalCompactIndexedPrimaryThenRelative.lean) also gives the order of choices when retaining the measured indices of the primary members. Its fixed slots use the original six directions. The three relative slots use primary parameter indices (5,4), (2,3) and (1,0) respectively, with numbering starting at zero. The first-edge curvature estimate has additional endpoint smallness conditions. Parameter regularity holds for every stage without those conditions.

The previously verified [preglue estimate](../../../JainFirst/Unconditional/CompactCompositionError/Rigid.lean) accepts any three based trips, and the [coefficient estimate](../../../JainFirst/Unconditional/HomotopyFibreCoefficient/CompactApplication.lean) accepts the given directed pair. Applying them to this choice discharges their outstanding parameter premise. This leaves their original estimates and hypotheses intact.

## Source history

Quadradot supplied [the original proof in #432](https://github.com/gexahedron/unit-vector-flows-lean/pull/432) at [d3a4c3760](https://github.com/gexahedron/unit-vector-flows-lean/commit/d3a4c37607860ff619865ce35f010725cb7bbfb0). The pinned compiler rejected the deprecated name `if_pos` with warnings as errors. The review branch retained that commit and changed only this use to `ite_eq_left` in the proof sources. The auditor checks direct imports, public and private origins, declaration kinds, type and body fingerprints, the guarded terminal axiom lists and all recursively collected axiom sets.

## Verification

Native run `1797147362574917000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Validation/OriginalCompactIndexedPrimaryThenRelativeAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 50 declarations, including 34 private ones, and checks 5 required public declarations. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49082680094, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49082680094/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 9401e44149a756b65301133cddbd3caa481250dd \
  --contribution ci/lean/contributions/compact-indexed-primary-then-relative.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 5000 --fresh
```
