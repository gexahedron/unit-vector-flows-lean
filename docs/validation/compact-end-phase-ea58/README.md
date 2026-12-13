# The physical phase at a compact end breaking

[Source a9a9aa0d9](https://github.com/gexahedron/unit-vector-flows-lean/commit/a9a9aa0d96c681c8731f7f2146480d5b9c7f3c81) in [PR #472](https://github.com/gexahedron/unit-vector-flows-lean/pull/472) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/633926c9f81e1baf4f1a948c64c13d75d223bc0a/blueprint/index.html#compact-homotopies--end-breaking-physical-phase) `compact-homotopies--end-breaking-physical-phase`.

## Application to the proof

[The physical test in v2](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L3042-L3061) is imposed only on the nonstationary autonomous component. [The application](../../../JainFirst/Unconditional/CompactEndPhase/Paper.lean) quantifies over each of the three [based trips](../../compact-bases-20261213.md) and every frame family on each original breaking. It also supplies such a family from the packet. This preserves the representative, its full shared chord, the central member at positive length, and the original weight. Nonstationarity is the hypothesis on the autonomous component in the statement.

[The shift](../../../JainFirst/Unconditional/CompactEndPhase/Component.lean) sends a point of the original component to its coordinate at longitudinal position s − L for a negative breaking or s + L for a positive one. On a fixed compact test window the center then equals the original map. The two centered frame translations of size L/2 exactly undo the shift along the autonomous arm. The [matrix calculation](../../../JainFirst/Unconditional/CompactEndPhase/Matrices.lean) therefore uses the same component transport and the same endpoint matrix at every late neck. The [readout equality](../../../JainFirst/Unconditional/CompactEndPhase/Window.lean) discards only the clock. It identifies the physical tubes on the whole fibre ball.

## The selected test

[One reference neck](../../../JainFirst/Unconditional/CompactEndPhase/Reference.lean) fixes the chart and the compactly supported covector, normalized to pair to one with the longitudinal derivative. The window is chosen around a point of nonzero derivative. [The pullback](../../../JainFirst/Unconditional/CompactEndPhase/Pullback.lean) uses equality on the entire ball to apply the inverse coordinate chart to every state in the original weighted region. It is the continuous linear functional on that very source. Its kernel is closed of codimension one.

In this fixed-boundary problem the increment changes the equation and leaves the tube unchanged. On the product domain the phase factors through projection onto the state. The interval supplied by the existing interior parameter lemma keeps the shifted parameter positive and inside the domain of the same physical residual formula.

## Verification

Native run `1797164174881463000` checked 7 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactEndPhase/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 216 declarations, including 167 private ones, and checks 17 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49108422088, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49108422088/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 633926c9f81e1baf4f1a948c64c13d75d223bc0a \
  --contribution ci/lean/contributions/compact-end-phase-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
