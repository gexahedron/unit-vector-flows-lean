# Ordered levels of the selected moving homotopy

[Source bdee70616](https://github.com/gexahedron/unit-vector-flows-lean/commit/bdee706165ef89120cdc7ecec4bdbe508ef9b28c) in [PR #376](https://github.com/gexahedron/unit-vector-flows-lean/pull/376) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/6a86102801ae3fb717c812b29253f4543c949e2d/blueprint/index.html#continuation-homotopies--parameter-ordered-levels) `continuation-homotopies--parameter-ordered-levels`.

## Application to the selected homotopy

[The graph theorem](../../../JainFirst/Unconditional/MovingHomotopyLevels/Graph.lean) fixes the replaced edge, a stage omitting it, both comparison families in opposite directions, their retained members and the one relative pair. Use the already selected pair for c. The original upper support is fixed, the lower one is the actual moving track, and the two complete chords belong to the same retained datum. The theorem applies to all these native strips with bounded energy. Restricting to state index −1 or 0 with the chosen weight, caps and character requires no change to the sequence. The positive number δ in this theorem is a concentration threshold, independent of the Fredholm weight.

At finite neck the sole prescribed centre is zero, including when the limiting neck is zero. At infinite neck the centres are exactly −T and T. [The prescribed equations](../../../JainFirst/Unconditional/MovingHomotopyLevels/Prescribed.lean) keep the decaying affine perturbation until the limit. They recover the original comparison members and their own lower tracks. Prescribed labels are never discarded for stationarity. Every extra centre escapes all prescribed ones. It lies eventually on one of the two outer regions or between the two transitions, with the corresponding signed lower support on each fixed window.

## Profiles and cost

[Profile](../../../JainFirst/Unconditional/MovingHomotopyLevels/Profile.lean) retains the native physical values, every chart derivative on the closed strip away from a finite set, both boundary conditions and the interior equation. Each exceptional point eventually carries the common positive mass at every fixed radius. The graph lift straightens the moving boundary by a shear. Undoing that shear on the same subsequence returns the original map and all its derivatives.

Choose χ to be the smaller of half the small-energy threshold and half the common signed end gap. A nonempty concentration set pays this amount even for a stationary limit. When the set is empty, convergence of the original mass on a detecting window gives positive energy, and the total bound gives finite energy. The horizontal estimate and the two signed tail realizations then give a nonstationary retained strip. Its gap yields a bounded window on which the original strips eventually pay χ. For any finite family these windows become disjoint, so N additional labels satisfy Nχ ≤ B.

## Simultaneous exhaustion

[Maximality](../../../JainFirst/Unconditional/MovingHomotopyLevels/Maximal.lean) concerns the number of extra labels with this fixed cost. Failure of exhaustion at any positive threshold, however small, produces a further escaping sequence of centres with that much mass. Its profile again costs χ, contradicting maximality. [The mass identity](../../../JainFirst/Unconditional/MovingHomotopyLevels/Footprint.lean) uses the original complex longitudinal window of radius two and the original varying density.

[Ordered](../../../JainFirst/Unconditional/MovingHomotopyLevels/Ordered.lean) keeps this exhaustion when the finitely many prescribed profiles are selected and the labels are sorted. Its bijection covers all prescribed and additional labels. Every positive ordered gap tends to infinity on this same subsequence. This proves local exhaustion. Removal of singularities, matching complete chords and comparing total energies are separate steps.

## Verification

Native run `1797092448556713000` checked 28 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingHomotopyLevels/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 669 declarations, including 548 private ones, and checks 76 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48996986412, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48996986412/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 6a86102801ae3fb717c812b29253f4543c949e2d \
  --contribution ci/lean/contributions/moving-homotopy-levels-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
