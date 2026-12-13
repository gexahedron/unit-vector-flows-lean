# A common small-energy bound for the actual three compact identities

[Source d95f9cfc5](https://github.com/gexahedron/unit-vector-flows-lean/commit/d95f9cfc57c1a56a2ea9b25744ee5e2d8cf7bad3) in [PR #440](https://github.com/gexahedron/unit-vector-flows-lean/pull/440) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/9401e44149a756b65301133cddbd3caa481250dd/blueprint/index.html#compact-comparisons--parameter-small-energy) `compact-comparisons--parameter-small-energy`.

## Which strips are estimated?

[The corrected application](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Paper.lean) takes the same six directed members as the [relative parameter selection](../../../JainFirst/Validation/OriginalCompactPaperRegularParameter.lean). It is valid at every fixed tuple, so in particular at the chosen one. The incoming sphere has end index 2 and uses RW then IW. The outgoing sphere has end index 0 and uses RO then IO. The torus has stage s before insertion and uses IU then RU. See the [base audit](../../compact-bases-20261213.md).

For each pair the [uniform estimate](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Uniform.lean#L64-L75) is applied with the valid vertex brane and the corresponding outer brane. Intersecting the three admissible bounds gives a positive common threshold and one nonnegative constant. The threshold tests the squared radius plus the integral of the original continuation density on the relative ball. The conclusion bounds the squared differential of the original strip in the sphere-product inclusion, multiplied by the squared radius, by the same quantity times the constant.

The quantifiers cover all nonnegative necks, all full endpoint paths, every point of the closed strip and each positive radius up to one quarter. The threshold and the constant are uniform in these variables. This application uses the existing analytic estimates directly. The earlier graph specialization is preserved as historical evidence only.

## Verification

Native run `1797147127631498000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/PaperAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 19 declarations, including 18 private ones, and checks 1 required public signature. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49082347236, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49082347236/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 9401e44149a756b65301133cddbd3caa481250dd \
  --contribution ci/lean/contributions/compact-sphere-small-energy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 4800 --fresh
```
