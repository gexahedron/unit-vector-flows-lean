# A uniform inverse for the three compact composition equations

[Source b346a9d75](https://github.com/gexahedron/unit-vector-flows-lean/commit/b346a9d75732abc11a0af92860e61302bfd2910c) in [PR #424](https://github.com/gexahedron/unit-vector-flows-lean/pull/424) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/71f19f5fb1ee625ab80a556336a1db4a2b9e0a77/blueprint/index.html#compact-homotopies--composition-uniform-inverse) `compact-homotopies--composition-uniform-inverse`.

## The exact problem

Take any proper stage, including the empty stage. The [three based trips](../../../JainFirst/Unconditional/CompactCompositionFrames/Three.lean#L94-L111) start at the incoming sphere, the outgoing sphere and the ordinary torus. Their respective middle data are the ordinary sphere, its Hamiltonian image and the selected incoming torus. On each trip, the [carrier](../../../JainFirst/Unconditional/CompactCompositionError/Rigid.lean#L48-L76) retains both outer chords, the common parametrized middle chord and two literal solutions with actual state index zero. There is no quotient by translation.

The [application](../../../JainFirst/Unconditional/CompactCompositionInverse/Three.lean) works for every fixed relative tuple and every selection of the [restored families](../../../JainFirst/Unconditional/CompactCompositionFrames/Family.lean#L81-L112) of #405. In particular it uses the one tuple selected for parameter regularity. At each neck the [operator](../../../JainFirst/Unconditional/CompactCompositionInverse/Pair.lean) is exactly the state derivative of that section at zero. Its source is the original weighted completion with the section's own trace planes. The target is the original $L^4$ realization in the equation's frame. The neck is fixed throughout differentiation.

## Why the hypotheses are available

[Endpoint selection](../../../JainFirst/Unconditional/CompactCompositionInverse/Endpoints.lean) uses the ordinary all-stage admissibility and the spectral and signed rate clauses of the original cylindrical packet. For the image datum it uses [the transported chord and jets](../../../JainFirst/Validation/OriginalCompactOutgoingUpperEndpoint.lean#L71-L125) of #420. The proof of [paper_endpoints](../../../JainFirst/Unconditional/CompactCompositionInverse/Packet.lean) uses equality of the incoming brane presentations and keeps the original parameter and weight. The general small-weight result in Weights.lean is independent of this application. No reduction of the selected weight is required.

The [chart argument](../../../JainFirst/Unconditional/CompactCompositionInverse/Original.lean) keeps the readout, surjectivity and actual index on the same physical strip. It compares two index witnesses for that very solution before using the zero index. The endpoint gaps allow both directional slopes on the closed interval. The [residual condition](../../../JainFirst/Unconditional/CompactCompositionInverse/Components.lean) quantifies over all full chord pairs. The theorem `six_members` intersects the conditions on all six directions before any member is selected. This residual set may be intersected with the other residual requirements of the initial selection. The zero entries in the definition of its reference trips merely specify unused fields. Its predicate reads the two families and ends, then tests the candidate parameter itself in both directions. The application allows different fixed members in the six directions as well as a shared parameter.

## Two-sided estimate

The [v2 argument](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1254-L1412) uses a comparison in both directions. On the [exterior patches](../../../JainFirst/Unconditional/CompactCompositionInverse/CompactExterior.lean), translate the two selected solutions to the centres $-T$ and $T$. The physical symbols agree after change of frame. The smooth weight contributes slopes approaching $-\delta$ and $\delta$ there. The change of frame and its inverse preserve both boundary traces.

On the [middle patch](../../../JainFirst/Unconditional/CompactCompositionInverse/Middle.lean), undo the flow along the very same middle chord. The stationary operator retains the time-dependent path of compatible structures. The estimates cover the growing interval $|s|<7T/16$. The tails converge there with their first jets. The relative perturbation tends to zero with its state derivative. The [formula](../../../JainFirst/Unconditional/CompactCompositionInverse/Formula.lean) includes the derivative of the inverse frame multiplied by the residual. This term matters because the centre is a preglue. The [operator defect](../../../JainFirst/Unconditional/CompactCompositionInverse/Defect.lean) tends uniformly to zero.

[Cutting and inserting](../../../JainFirst/Unconditional/CompactCompositionInverse/Patches.lean) give an identity partition and two commutator estimates. [The forward estimate](../../../JainFirst/Unconditional/CompactCompositionInverse/TwoSided.lean) yields a uniformly bounded right inverse. The reverse estimate applied to a kernel element in the smooth weight gauge forces it to vanish. These two facts give both inverse identities back in the original norm. Finally, [common_inverse](../../../JainFirst/Unconditional/CompactCompositionInverse/Finite.lean) takes one bound and one neck threshold over the full finite dependent products, including empty fibres. The finiteness input is explicit. The estimate does not assert nonlinear coverage.

## Verification

Native run `1797126245535572000` checked 44 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactCompositionInverse/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1378 declarations, including 978 private ones, and checks 119 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49052676310, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49052676310/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 71f19f5fb1ee625ab80a556336a1db4a2b9e0a77 \
  --contribution ci/lean/contributions/compact-composition-inverse-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
