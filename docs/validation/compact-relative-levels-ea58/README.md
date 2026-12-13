# Ordered levels of the three compact relative families

[Source 055446241](https://github.com/gexahedron/unit-vector-flows-lean/commit/05544624121a19af22e5046953871bf94cb59e6c) in [PR #456](https://github.com/gexahedron/unit-vector-flows-lean/pull/456) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/2f0f620208969b676b236d9587e783715ad4e036/blueprint/index.html#compact-comparisons--parameter-ordered-levels) `compact-comparisons--parameter-ordered-levels`.

## Application

[The graph theorem](../../../JainFirst/Unconditional/CompactRelativeLevels/Paper.lean) fixes the three [based trips of v2](../../compact-bases-20261213.md) before the sequence. Their orders are RW followed by IW at auxiliary end 2, RO followed by IO at auxiliary end 0, and IU followed by RU at the ordinary stage. It takes the original six fixed parameters and one common triple of relative parameters. The outgoing sphere comparison uses its actual Hamiltonian image, with the [transversality and energy gap](../../../JainFirst/Unconditional/CompactRelativeLevels/Costs.lean) for that image. No later choice changes a member, a brane or a complete chord.

[AllLevels](../../../JainFirst/Unconditional/CompactRelativeLevels/Uniform.lean) covers every bounded-energy sequence of the physical solutions at those endpoints. In particular it applies at either required state index, −1 and 0, by the [fixed-index energy theorem](../../../JainFirst/Unconditional/CompactRelativeEnergy/Paper.lean) at the same weight. There is no extra class, regularity or convergence assumption on the maps. At any finite limit, including zero, it retains the centre at zero. At an infinite limit it retains both translated member equations, in order, even when one or both profiles are stationary.

## The extraction and its cost

[Each profile](../../../JainFirst/Unconditional/CompactRelativeLevels/Read.lean) carries its coefficient limit, both boundary traces, the physical equation and convergence of all chart derivatives off the same finite puncture set. The concentration predicate gives positive source mass in every neighbourhood of each recorded point. On further subsequences these witnesses are retained. The [ordered family](../../../JainFirst/Unconditional/CompactRelativeLevels/Ordered.lean) uses one strictly increasing subsequence, with all prescribed and additional centres enumerated in increasing order and with all intervening distances tending to infinity.

In the middle of a diverging neck a bounded additional centre may still see a small perturbation at every finite length. [Joint convergence](../../../JainFirst/Unconditional/CompactRelativeLevels/Joint.lean) in the family parameter and the first jet, followed by [dominated convergence on compact windows](../../../JainFirst/Unconditional/CompactRelativeLevels/Mass.lean), handles the varying density there. Every extra centre [costs a positive amount of source energy](../../../JainFirst/Unconditional/CompactRelativeLevels/Gap.lean). A puncture supplies this directly, including for a stationary limit. Without punctures the recovered autonomous strip has positive energy and the [physical gap](../../../JainFirst/Unconditional/CompactRelativeLevels/Tail.lean) applies.

The number of extra centres times their common positive cost is at most the energy bound. [Exhaustion](../../../JainFirst/Unconditional/MovingHomotopyLevels/Maximal.lean) quantifies the tolerance after the subsequence and all centres are chosen. For each positive tolerance there is a separation distance beyond which all remaining radius-two windows eventually have smaller mass. The assertion leaves the total energy of a long intervening region to the later comparison argument.

## Verification

Native run `1797153977916359000` checked 12 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactRelativeLevels/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 199 declarations, including 152 private ones, and checks 24 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49092648497, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49092648497/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 2f0f620208969b676b236d9587e783715ad4e036 \
  --contribution ci/lean/contributions/compact-relative-levels-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 5000 --fresh
```
