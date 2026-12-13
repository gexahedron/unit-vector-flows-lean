# Coverage near a composition of compact comparisons

[Source 88b47ff06](https://github.com/gexahedron/unit-vector-flows-lean/commit/88b47ff06e4593c3fdea487312819f9a3d89d265) in [PR #459](https://github.com/gexahedron/unit-vector-flows-lean/pull/459) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/a36c419a5051e9fa93179817e1c69b80f9f9fe7a/blueprint/index.html#compact-homotopies--composition-coverage) `compact-homotopies--composition-coverage`.

## Application to v2

[The selected application](../../../JainFirst/Unconditional/CompactCompositionCoverage/Paper.lean) fixes the same six members and relative triple on the [three based trips](../../compact-bases-20261213.md). The auxiliary sphere at end 2 uses RW followed by IW. The auxiliary sphere at end 0 uses RO followed by IO. The ordinary torus uses IU followed by RU. The fixed-member regularity tests are transported by equality of the original sets, and the proof accepts every original selection of frames. No choice changes the branes, parametrized paths, weight, classes or coefficients.

For each rigid product, [the correction](../../../JainFirst/Unconditional/CompactCompositionCoverage/Tail.lean) is chosen before the sequence. At each sufficiently large length it solves the original equation in the retained tube, is unique on its small ball and tends to zero in the weighted norm as the neck grows. [Coverage](../../../JainFirst/Unconditional/CompactCompositionCoverage/Branch.lean) gives eventual equality of the entire native maps at the original lengths. The bound is arbitrary, and no new subsequence is taken in that conclusion.

## From the two readings to the whole strip

Smooth convergence in the two canonical frames gives convergence of the physical energy densities on both translated windows. Their limiting integrals exhaust the total by the energy hypothesis in this action. [Every additional quiet window](../../../JainFirst/Unconditional/CompactCompositionCoverage/Chord.lean) therefore has an autonomous limit without a puncture. The limit has zero energy and is a complete Hamiltonian chord. This argument uses coefficient convergence even at bounded centres between the members.

[Finiteness of the original chord sets](../../../JainFirst/Unconditional/CompactCompositionCoverage/Away.lean), continuity on each intervening region and the two specified readings identify the correct paths throughout. The [comparison with the physical splice](../../../JainFirst/Unconditional/CompactCompositionCoverage/Compare.lean) keeps the Hamiltonian flow. The resulting [whole-strip estimate](../../../JainFirst/Unconditional/CompactCompositionCoverage/Whole.lean) gives uniform proximity at the actual lengths.

## Recovery

[Weighted end estimates](../../../JainFirst/Unconditional/CompactCompositionCoverage/Outer.lean) and [both trace conditions](../../../JainFirst/Unconditional/CompactCompositionCoverage/Trace.lean) put each nearby native solution back in the same equation. [Uniform uniqueness](../../../JainFirst/Unconditional/CompactCompositionCoverage/Capture.lean) identifies it with the chosen correction. This step requires neither an assumed small weighted norm of the approaching solutions nor any equality of integral sequence classes. Establishing convergence to the sum of energies from a matched extraction is a separate step of the based homotopy proof.

## Verification

Native run `1797157270246240000` checked 13 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactCompositionCoverage/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 511 declarations, including 420 private ones, and checks 22 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49097771275, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49097771275/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base a36c419a5051e9fa93179817e1c69b80f9f9fe7a \
  --contribution ci/lean/contributions/compact-composition-coverage-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
