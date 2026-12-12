# One regular parameter for all selected moving homotopies

[Source a096af479](https://github.com/gexahedron/unit-vector-flows-lean/commit/a096af479cbf3f1e9e477ef398c06f3378b49c8d) in [PR #363](https://github.com/gexahedron/unit-vector-flows-lean/pull/363) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/223d52446e7d4b1c2eb80e0802550a53baff8837/blueprint/index.html#continuation-analysis--parameter-regularity) `continuation-analysis--parameter-regularity`.

## Original choice

Fix a graph and the edge being replaced. Keep the selected end tuple, the test window, its parameter and the regular stage parameters. For every proper stage and direction use the given continuation family and its selected parameter, followed by the opposite family at its own selected parameter. The rate conditions at both ends refer to the same positive weight. No perturbation of the endpoints, coefficient data or boundary tracks enters this choice.

The [selection theorem](../../../JainFirst/Unconditional/RelativeParameterRegularity/Selected.lean) gives one pair c in the prescribed open ball of radius ρ about zero. It works for every proper stage, both directions, every ordered pair of full chords, every finite nonnegative neck and every native strip at those values. Hence one can use this same c in the closed ball with radius ρ for the subsequent estimates. Only c is chosen. The identity face and the fixed members in the two limits remain those of the given translated family.

## Derivative at the actual zero

The [moving application](../../../JainFirst/Unconditional/RelativeParameterRegularity/Moving.lean) uses the section selected by exists_movingJointSection at each centre. Its original open chart carries the time, the relative parameter and the entire compactified physical map. MovingRegularAt asks for the derivative at the point representing the claimed solution, which may be away from the chart centre. The unknowns are the weighted state and the real neck. The relative Hilbert pair is fixed. The conclusion includes Fredholmness and the index of the geometric derivative, so the real direction is counted.

At zero neck the chart is centred at the very solution being tested. The autonomous state derivative is onto for every c. Including the real direction preserves that surjectivity. At positive neck the derivative including all parameters is onto at the centre, and the geometric block is Fredholm. [The local argument](../../../JainFirst/Unconditional/RelativeParameterRegularity/Local.lean) regroups the variables by a linear equivalence, uses openness and local constancy of the Fredholm index and applies the local Sard–Smale theorem. In the native topology the image of the resulting open set of zeros is open by the original chart homeomorphism. Its exact parameter readout identifies a single closed nowhere dense exceptional set in the original Hilbert pair.

## Global quantifiers

[The countable cover](../../../JainFirst/Unconditional/RelativeParameterRegularity/Global.lean) is taken in the positive part of the second countable native carrier. This keeps all solutions, without an energy bound or a change of topology. The [fibre theorem](../../../JainFirst/Unconditional/RelativeParameterRegularity/Residual.lean) combines this countable choice with the universal identity face. The finite carrier of stages, directions and ordered full chords then gives a dense intersection. The open ball meets that intersection before c is fixed. This is the same relative regularity problem tracked in [claim #221](https://github.com/gexahedron/unit-vector-flows-lean/issues/221). Coefficient identities and compactification are separate actions.

## Verification

Native run `1797079606895109000` checked 6 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeParameterRegularity/MovingAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 274 declarations, including 197 private ones, and checks 12 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48975952706, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48975952706/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 223d52446e7d4b1c2eb80e0802550a53baff8837 \
  --contribution ci/lean/contributions/moving-parameter-regularity-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5800 --fresh
```
