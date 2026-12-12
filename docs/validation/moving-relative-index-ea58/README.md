# The state index of the selected moving homotopy

[Source 9dc85b961](https://github.com/gexahedron/unit-vector-flows-lean/commit/9dc85b961f6134b51332b3a922ba96d7c78f7324) in [PR #356](https://github.com/gexahedron/unit-vector-flows-lean/pull/356) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/5600752944a2572ba2f74c663ef7316517a56e1c/blueprint/index.html#cylindrical-comparison--actual-index-attachment) `cylindrical-comparison--actual-index-attachment`.

## Contract and application

The [relative-index equation in the paper](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L745-L757) compares the map derivatives of two solutions with the same ordered ends. Its [energy application](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L995-L1004) fixes the area at fixed state index, after the planar collar in the moving case. The homotopy direction must be held fixed in each derivative.

The [collared formula](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHChosenRelativeIndex.lean) allows both choices of direction. For a stage omitting the replaced edge, fix the actual packet weight, window, axes, end data and two full Hamiltonian chord paths. Choose two solutions at any nonnegative necks and perturbations, including neck zero. The two forward and reverse families and their parameters can even be chosen separately within those same ordered ends. Give the theorem the two retained native sections. It identifies the difference of the indices of their derivatives in the state variable at zero with the native Maslov character on the signed difference of their original collared classes. No external parameter direction enters either index.

The [capped formula](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHCappedIndex.lean) fixes the two families and their parameters before varying the necks and local perturbations. The endpoint charts depend on the full paths. For each pair of solutions one choice of caps and a common threshold works for every pair of independent late cuts and every such pair of original sections. It uses the [same signed class on the caps](../../../JainFirst/Unconditional/ContinuationCollaredMaslov/SelectedRelativeApplication.lean). A reference solution with the same ends suffices to compare areas. No assertion here uses a broken chain as a solution. The matched-chain index identity remains a separate action.

## Preserving the actual state derivative

The [auxiliary calculation](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHJointRelativeIndexInterop.lean) builds a simultaneous physical and joint readout, computes the normalized index and follows the original collar prism to the native phase. The [chosen sections](../../../JainFirst/Unconditional/RelativeContinuationFredholm/MovingJointSection.lean) need not have chosen those charts. The [frame comparison](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/PhysicalFrameChange.lean) recovers the actual vertical derivative at the common centre by a Gram inverse. The product rule for the [physical equation](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/PhysicalStateJet.lean) includes both first derivatives of the transition. The [two trace equivalences](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHTraceEquivalence.lean) use the original brane tangents, including the direction-dependent reference gauge at zero neck. The bounded changes act on the two completed Sobolev domains and the target. Their intertwining gives [the index of the very derivative supplied by the caller](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHChosenIndex.lean). No uniqueness of a Fredholm chart is needed.

## Source history

This continues the finite-neck part of [the earlier index work](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) at `62078c2465040950d86876bb9da27bb90f6c407e` and [claim #167](https://github.com/gexahedron/unit-vector-flows-lean/issues/167). The original [Linux run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48435623968/attempts/1) left [a dependency checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48435623968/artifacts/16370686998). The first 28 implementations use the dual readout route with repaired elaboration. The [intermediate source](https://github.com/gexahedron/unit-vector-flows-lean/commit/0dca82d886d57dd153e06b361e2b3b1df5874ae0) and its [run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48969814453/attempts/1) did not yet identify arbitrary retained sections. The ten further modules establish that identification and the cap application. The selected single continuation and compact end problems belong to a different contract.

The review compared all 8,688 inherited project modules against the paths changed on main since the branch point. The integration at `1767d8baaab8f5f49dd09946d7c2ce3c65e1cc34` did not alter any of these inputs.

## Verification

Native run `1797088331212477000` checked 39 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHIndexAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1792 declarations, including 1465 private ones, and checks 66 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48989969395, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48989969395/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 5600752944a2572ba2f74c663ef7316517a56e1c \
  --contribution ci/lean/contributions/moving-relative-index-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
