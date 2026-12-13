# The state index of a compact relative strip compared with a matched string

[Source 7993d4c1b](https://github.com/gexahedron/unit-vector-flows-lean/commit/7993d4c1b5bce0af2c4380a7e4c5a91cc731553a) in [PR #448](https://github.com/gexahedron/unit-vector-flows-lean/pull/448) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/0b48415bd563e3eb3c65ee88b83e275c386b92cd/blueprint/index.html#compact-comparisons--matched-index) `compact-comparisons--matched-index`.

## Application to v2

The [matched-index theorem](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndex.lean#L268-L303) takes the ordered pair of compact families, both fixed parameters, the relative coordinate and the weight once. The outside datum is the same at both ends of a finite neck. For each of the [three rows](../../compact-bases-20261213.md) use the two fixed members and the indicated coordinate of the **same** selected tuple. The endpoint hypotheses come from [selected_endpoint and ordinary_endpoint](../../../JainFirst/Unconditional/CompactCompositionInverse/Endpoints.lean) on auxiliary ends 2 and 0 and the ordinary stage before insertion. The physical outgoing image is the middle datum of the second trip. Its attachment remains a separate input.

The [finite-neck predicate](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndex.lean#L113-L144) records the signed class of the represented native strip. A centred packet reads the derivative in the state variable. A regular chart can instead represent this strip at another zero. In that case the [state calculation](../../../JainFirst/Validation/OriginalCompactHeldFiniteNeckStateLowerBound.lean) removes the neck direction at that zero, freezing both parameters. The homeomorphism identifies the zero uniquely. There is no assumption that the unknown geometric index equals an analytic index.

The [representative construction](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndex.lean#L147-L266) builds a certified frame at the centre, checks the actual brane traces and compares its index with that of the supplied section. The regional readout identifies the signed class with the one at the represented zero. The only use of the older held-torus module is its general embedding identity. There is no reliance on its stage specialization.

The source may have length parameter zero. The nonempty string admits finite-neck rows, [both fixed directions and both autonomous data](../../../JainFirst/Unconditional/FixedContinuationChain/CompactChain.lean#L100-L123). Its keys include the parametrized path and linearized flow. The [cap calculation](../../../JainFirst/Unconditional/FixedContinuationChain/CompactActualK.lean) shows that the source minus the sum of the levels has zero labelled boundary and computes the index difference as its Maslov number. This compares supplied rows. It requires neither extraction of a limiting string nor equality of its signed class with that of the source.

## Source history

This preserves Quadradot’s [original source](https://github.com/gexahedron/unit-vector-flows-lean/pull/429) at `960474ba49c19995a4fe1cb1d6bfe1fb800a1dd5`. The [first hosted run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49058262917/attempts/1) timed out during dependencies. Its [checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49058262917/artifacts/16661049067) did not certify the matched-index root. On a warm local run the abbreviated section binders failed to elaborate and the two guarded theorems were absent. This follow-up expands the ambient brane and boundary types and gives explicit membership proofs for the two sides. The theorem proofs, guards and inventory are unchanged.

## Verification

Native run `1797150691180969000` checked 2 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Validation/OriginalCompactRelativeMatchedIndexAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 59 declarations, including 32 private ones, and checks 5 required public declarations. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49087555338, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49087555338/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 0b48415bd563e3eb3c65ee88b83e275c386b92cd \
  --contribution ci/lean/contributions/compact-relative-matched-index-381.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
