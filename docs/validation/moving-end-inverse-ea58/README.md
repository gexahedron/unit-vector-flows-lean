# Uniform inversion for both end breakings of the moving homotopy

[Source c9f23ae27](https://github.com/gexahedron/unit-vector-flows-lean/commit/c9f23ae27ed92f41c84fec8ecac97c89a5e1f5d3) in [PR #436](https://github.com/gexahedron/unit-vector-flows-lean/pull/436) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/be003da94284e388121b7a70cfbd642357ff3a7f/blueprint/index.html#continuation-homotopies--end-breaking-uniform-inverse) `continuation-homotopies--end-breaking-uniform-inverse`.

## Statement and choices

[The application](../../../JainFirst/Unconditional/MovingEndInverse/RetainedInverse.lean) treats every proper stage, including the empty one, and either based order. The two fixed moving comparison members, the regular relative parameter, the weight, the full end paths and the graph data are held throughout. It exhibits the regular autonomous profile, representatives and frame families. Given any such fixed representatives and retained frame families, and any requested starting length, it gives one positive bound and one threshold at least that large for both attachments.

The [physical slice](../../../JainFirst/Unconditional/MovingEndInverse/PhysicalPhase.lean) evaluates the translated interior test on the displacement in the actual frame with the original weight removed. It fixes the translation of the nonstationary autonomous representative. The length increment of the moving homotopy is a genuine unknown. [The inverse assertion](../../../JainFirst/Unconditional/MovingEndInverse/Weighted.lean) exhibits a continuous linear equivalence from the kernel of this phase times the real line to the original target. Its forward map equals the actual derivative composed with the slice inclusion. The norm bound is on the inverse of this equivalence.

## The derivative on a long strip

[The centre calculation](../../../JainFirst/Unconditional/MovingEndInverse/Attach.lean) identifies the first-order state operator together with the actual parameter column. [The column comparison](../../../JainFirst/Unconditional/MovingEndInverse/PullColumn.lean) uses that same derivative in the member patch. It also accounts for the dependence of the moving brane on the length.

The two components are separated by the full gluing length. [The patch argument](../../../JainFirst/Unconditional/MovingEndInverse/Triplet.lean) uses half that length as its internal variable. A stationary comparison at the midpoint estimates the overlap using the signed weight on the relevant end. This is an auxiliary linear problem at the common chord. It introduces no extra strip, phase or free gluing variable. [The stationary estimate](../../../JainFirst/Unconditional/MovingEndInverse/NeckPatch.lean) includes the difference between the smooth and signed weights. The two other local problems use the invertible state-plus-length member and the autonomous operator with its single translation direction removed.

The [translated test](../../../JainFirst/Unconditional/MovingEndInverse/OrbitUnit.lean) has unit response on the autonomous translation. The other insertions vanish on its support. The parameter increment enters only the homotopy patch. Combining the cut equations and recovering cut inputs gives a two-sided inverse with a uniform bound after returning to the held weighted spaces. The [input](../../../JainFirst/Unconditional/MovingEndInverse/Input.lean) and [output](../../../JainFirst/Unconditional/MovingEndInverse/Output.lean) forms use the corresponding opposite translations.

## Why one threshold suffices

For a sequence of state-index −1 moving members the [energy estimate](../../../JainFirst/Unconditional/MovingEndInverse/EnergyBound.lean) and [ordered extraction](../../../JainFirst/Unconditional/MovingEndInverse/Selection.lean) give a complete matched list on one subsequence. The [transition integral](../../../JainFirst/Unconditional/MovingEndInverse/Integral.lean) is evaluated on that list with all physical paths fixed. The cap contributions at each intermediate full path cancel. Comparison of the resulting limit with the disjoint-window energy lower bound gives the [index inequality](../../../JainFirst/Unconditional/MovingEndInverse/Numeric.lean).

A split list has nonnegative indices at both fixed members and every autonomous component. At finite length the sole possible negative member has positive length and carries all the energy. [The exclusion argument](../../../JainFirst/Unconditional/MovingEndInverse/NoSplit.lean) thus prevents splitting, followed by [vanishing of the excess mass](../../../JainFirst/Unconditional/MovingEndInverse/Vanishing.lean) at escaping windows and at concentration points. The resulting convergence and isolation in the original parameter fibre prove [finiteness including the length coordinate](../../../JainFirst/Unconditional/MovingEndInverse/MemberFinite.lean).

[The finite configuration argument](../../../JainFirst/Unconditional/MovingEndInverse/Application.lean) combines the rigid moving members with the finite autonomous translation quotients along the full matching chord. Taking common bounds over those products completes the operator estimate. Coverage by the nonlinear correction curves is a separate action.

## Verification

Native run `1797146258096317000` checked 165 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingEndInverse/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 10092 declarations, including 8537 private ones, and checks 346 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49081074051, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49081074051/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base be003da94284e388121b7a70cfbd642357ff3a7f \
  --contribution ci/lean/contributions/moving-end-inverse-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
