# Uniform frames at both ends of a moving homotopy

[Source d8d594c5e](https://github.com/gexahedron/unit-vector-flows-lean/commit/d8d594c5e92507b81ecc9b9abbf819dc0571e80b) in [PR #412](https://github.com/gexahedron/unit-vector-flows-lean/pull/412) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/cc0a339ab2c18b3e898a87ef5973bfe8adaef78c/blueprint/index.html#continuation-homotopies--end-breaking-uniform-frames) `continuation-homotopies--end-breaking-uniform-frames`.

## The retained breaking

At the [two moving ends of v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3021-L3052) fix a positive parameter $T_0$, the two actual members, the relative perturbation, the selected direction and the stage. [The application](../../../JainFirst/Unconditional/MovingEndFrames/Selected.lean) uses the weight of the original cylindrical packet. Its end hypotheses give the bounds on the actual autonomous and moving strips. The argument works before restricting to the prescribed indices, so it applies in particular to the rigid joint strip and the chosen translated representative of the autonomous component. It does not choose a new representative.

The [negative](../../../JainFirst/Unconditional/MovingEndFrames/Negative.lean) and [positive](../../../JainFirst/Unconditional/MovingEndFrames/Positive.lean) constructions use the original preglue at the matched full chord. For the negative breaking the left strip is $u(s+R,t)$ and the right strip is the given moving member. For the positive breaking the moving member is on the left and the right strip is $u(s-R,t)$. In each case the transition has half-width one about $-R/2$ or $R/2$. Translating that window to zero gives the bounds for a fixed pair of maps. [Undoing the translation](../../../JainFirst/Unconditional/MovingEndFrames/MapBounds.lean) gives compact range and first jet bounds in the physical coordinate before any weighted space is formed. One threshold can be taken at least $2T_0+4$.

## Uniformity

[Two fixed transports](../../../JainFirst/Unconditional/MovingEndFrames/Rotations.lean) supply the matrix field with bounded first jets on the full preglue and the specified exterior formulas. At zero longitudinal coordinate the moving member fixes the same auxiliary axes at every long neck. The reference shear leaves all sphere factors unchanged. Its compact range and first derivative estimates, together with the bounded clock, put the actual frames into one compact set. [The family](../../../JainFirst/Unconditional/MovingEndFrames/Family.lean) retains those same fields in the completed equations. Its radius, finite readout, feature set and first derivative bound are independent of $R$.

[The physical readout](../../../JainFirst/Unconditional/MovingEndFrames/Readout.lean) is the original tube followed by the shear to the new parameter. Each order of its derivatives has a bound on the product of $[T_0-1,T_0+1]$, the compact clock and frame sets, and the closed fibre ball of the common radius. Its formula on the open fibre ball agrees with the actual tube. For $|\sigma|<\min(1/2,T_0/2)$ the parameter $T_0+\sigma$ is positive. [The shear](../../../JainFirst/Unconditional/MovingEndFrames/Increment.lean) preserves the full outer chords, gives both required boundary tracks and fixes the entire tube on the translated support of any fixed compact phase test for large $R$. At zero increment and zero state its map is the literal preglue. [The tangent identities](../../../JainFirst/Unconditional/MovingEndFrames/Traces.lean) carry both true moving and fixed tangent spaces into the original two source planes.

## The equation and its norm

At each $R$ the reference planes define one completed weighted strip source. Its product with the real increment carries the [joint equation](../../../JainFirst/Unconditional/MovingEndFrames/Chart.lean). The source norm is unchanged. The target uses fourth powers against volume restricted to the open strip. On the smooth core the section is precisely the physical residual at $T_0+\sigma$ in the displaced frame multiplied by $e^{\delta |s|}$. In particular the weight remains centred at the original origin.

[Restoration](../../../JainFirst/Unconditional/MovingEndFrames/Joint.lean) subtracts the zeroth order value at the fixed reference parameter and centre only once. The [offset](../../../JainFirst/Unconditional/MovingEndFrames/Restored.lean) is that same weighted defect, supported in the displaced transition interval. Adding it back preserves the complete parameter derivative. The support of the offset may depend on $R$. The parameter window and the tube bounds do not. This proves the frame and equation action. The sliced inverse and the coverage of nearby solutions are separate questions.

## Verification

Native run `1797121430082657000` checked 23 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingEndFrames/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1271 declarations, including 1005 private ones, and checks 52 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49045429199, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49045429199/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base cc0a339ab2c18b3e898a87ef5973bfe8adaef78c \
  --contribution ci/lean/contributions/moving-end-frames-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
