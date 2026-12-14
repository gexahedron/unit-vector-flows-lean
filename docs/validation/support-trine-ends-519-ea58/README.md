# The fixed-end geometry on a retained trine family

This verifies [Quadradot’s construction](https://github.com/gexahedron/unit-vector-flows-lean/pull/519) at [the original commit](https://github.com/gexahedron/unit-vector-flows-lean/commit/172a7896f9a050f3cfc9866fdfec8160559d4cd6). The [repair](https://github.com/gexahedron/unit-vector-flows-lean/commit/aa92a8463de3deec41667e2ab64d5853afaf5668) makes the selected height family explicit in the section parameters of both gluing modules. In the single-profile case it uses `Fin.eq_zero` to identify the only centre. The theorem statements, geometric choices and original auditor are unchanged. The output is the geometric input to the [six-degree restriction](../pair-square-support-ea58/README.md).

## Which family is used

Fix the amplitude and take the positive bound in [exists_retained_pairSquare_ends](../../../JainFirst/Validation/OriginalTrinePairSquareEnds.lean). For every original retained input below it, the same height family, parameter, rate, weight and local index system determine the entire fixed-end stratum at each chord. A single coherent family of collars is obtained from the finite gluing data in that input.

The interior uses the original native quotient topology. The local interval charts retain the integral class. The broken pair at a chord i is indexed by the actual intermediate chord z. Its two components run from i to z and from z to i. The collar carrier stores the output component first, so the two entries are reversed when applying the inverse label maps. Both integral classes are retained. The same chosen gluing map gives recovery, convergence as the neck grows and eventual coverage. Separation and uniqueness concern these physical readings.

The index difference from the stationary strip forces energy 2π. Without a concentration point there are either one or two levels. In the critical case the original subsequence has the class of the classified first disc. The [class computation](../../../JainFirst/Validation/OriginalTrinePairSquareDisc.lean) keeps the sign and the native labels. With the negative degree used by the Laurent weights, the two hemispheres of a torus factor both give the inverse of its variable. A trine basis class gives one variable divided by the product of the other two. Thus only the six allowed degrees can arise that way. No glued disc or parity count at a disc is required.

## Verification

[Source](https://github.com/gexahedron/unit-vector-flows-lean/commit/aa92a8463de3deec41667e2ab64d5853afaf5668) · [Manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/aa92a8463de3deec41667e2ab64d5853afaf5668/ci/lean/contributions/retained-trine-pair-square-ends.json) · [Compiler checks](checked.json) · [Axiom transcript](audit.txt)

Native run `1797219406858490000` checked the nine implementation modules and their separate [auditor](../../../JainFirst/Validation/OriginalTrinePairSquareAudit.lean) with warnings as errors. The review matched all 66 owned declarations, including 39 private declarations, and checked 18 public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. The source files, controller, compiler, imported inputs, outputs, logs and 115632 inherited artifact hashes matched the receipts. All 106 audit records matched the incremental run, including the 18 complete public signatures, two authored private heads and 14 axiom guards. The auditor checks closed declaration bodies directly and records type fingerprints.

The [shared build procedure](../../build-cache.md) applies to an isolated checkout of the source above. Separate hosted run [49206572032/1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49206572032/attempts/1).

```sh
python3 tools/lean/local_ci.py plan --base a0c369e0f4e539a0c411fdcfb79dd4f03b35f4e9 --contribution ci/lean/contributions/retained-trine-pair-square-ends.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
