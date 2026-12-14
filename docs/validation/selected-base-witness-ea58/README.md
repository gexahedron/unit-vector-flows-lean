# A kernel vector at the empty stage

[Source 9896c47e5](https://github.com/gexahedron/unit-vector-flows-lean/commit/9896c47e5271674861d58faeae6ff3c7124f7c11) in [PR #534](https://github.com/gexahedron/unit-vector-flows-lean/pull/534) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/0642b5f3a4af248d1d40e42354eec746e61c0bfe/blueprint/index.html#base-kernel-witness) `base-kernel-witness`.

## The vector

The full chord space of the empty stage is nonempty by [the split product construction](../../../JainFirst/Unconditional/OrdinaryStage/BaseStage.lean). Take the constant vector with value one on these generators. By the zero operator calculation it belongs to the kernel. Any preimage would give zero equal to one on the chosen chord.

The statement `base_witness` includes actual finite enumerations of the chord set and the isolated orbit fibres. The graph argument uses `base_failure`. A putative kernel inclusion supplies its own enumerations. Applying `one_outside` with exactly those enumerations contradicts the purported inclusion. Both proofs therefore use the same constant vector.

## Verification

Native run `1797214187028779000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/SelectedBaseWitness/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 20 declarations, including 13 private ones, and checks 4 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49196556631, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49196556631/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 0642b5f3a4af248d1d40e42354eec746e61c0bfe \
  --contribution ci/lean/contributions/selected-base-witness-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
