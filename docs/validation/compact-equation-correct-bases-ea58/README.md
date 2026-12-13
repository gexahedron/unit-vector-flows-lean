# Local limits for the corrected compact comparisons

[Source ee8f48ae2](https://github.com/gexahedron/unit-vector-flows-lean/commit/ee8f48ae2b70c7c683f1a9063089a3cd7d25a744) in [PR #444](https://github.com/gexahedron/unit-vector-flows-lean/pull/444) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/d95f9cfc57c1a56a2ea9b25744ee5e2d8cf7bad3/blueprint/index.html#compact-comparisons--parameter-equation-passage) `compact-comparisons--parameter-equation-passage`.

## Application to v2

[The graph application](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Paper.lean) uses [the small-energy estimate](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Paper.lean) at exactly the input families, six primary parameters and three relative coordinates. End 2 uses RW then IW. End 0 uses RO then IO. The ordinary torus before insertion uses IU then RU. This order matters for translating the equation. See the [base audit](../../compact-bases-20261213.md).

For each row, [the canonical coefficient alternatives](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Canonical.lean#L48-L57) allow a finite translated neck, the exterior autonomous datum, a translate of either directed member, or the middle autonomous datum. The actual incoming sphere has the ordinary sphere in the middle and the torus has auxiliary end 1 in the middle. At the outgoing end the middle datum is the prescribed Hamiltonian image.

The [limit statement](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/Passage.lean#L51-L60) exhibits a strictly increasing subsequence, a finite concentration set and the native limiting map. It includes local uniform convergence, smooth convergence in physical charts, the actual interior equation and the two boundary conditions off the finite set. The mass parameter is half the common positive threshold. Removal of punctures and the ordering of levels remain separate arguments.

## Verification

Native run `1797147957778738000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactHomotopyEquationPassage/PaperAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 19 declarations, including 18 private ones, and checks 1 required public signature. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49083293316, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49083293316/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base d95f9cfc57c1a56a2ea9b25744ee5e2d8cf7bad3 \
  --contribution ci/lean/contributions/compact-equation-correct-bases-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 1 --memory-mib 4800 --fresh
```
