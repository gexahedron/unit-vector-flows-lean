# Independent latest-main compatibility check

## Immutable scope and conclusion

The fully accepted proof source is `0fd6fcdf8cf404ab1b45fd589e537448ea84df43`, checked by run `48199369452` in integration `8120a2aab65eb74d79555573b972817d1ce5447e` over actual base `91b15b1071cda809af2291ec25274899fa6ec472`.

This check observes main at `9b72de389a0bca559c23b5c757ba918ceeb589ed`, tree `87441963ec4c9bb329fe01bf4f212e86c5c69ba1`. The main update is compatible with the accepted proof at this exact snapshot: it adds twelve unrelated Lean modules and changes coordination prose. No existing Lean module, imported dependency, compiled configuration, common checking control, paper source, action contract, source-audit metadata or frozen layout is modified or deleted. This scoped check identifies no reason for a new integration run. It does not assert anything about later main updates and does not claim a new Lean execution.

## Complete delta from the tested base

| Git status | Path |
| --- | --- |
| A | `JainFirst/NativeInterface/UnitDiscMarkedMorrey.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedCartesianLinearization.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedCartesianReadback.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedCompactPrincipalReadback.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedCompactVerticalFrame.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedFeatureTailRate.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHFixedFrozenCoefficientRate.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FiniteHSignedFrameMatrixProfile.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/FixedNativePotentialContinuity.lean` |
| A | `JainFirst/Unconditional/ContinuationActualIndex/RetainedMovingKCollarPrismFold.lean` |
| A | `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLiftIdentity.lean` |
| A | `JainFirst/Unconditional/DiscNonlinear/DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreOnSlice.lean` |
| M | `blueprint/coordination.md` |

All active action records are unchanged. The equation-continuity action remains Open with its original statement, assumptions and two prerequisites; its canonical digest is `9ee1187d14d0fd692179bcf287f9771870a8a5ae21726f1d791b37bec8f87491`. The own-action claim text is unchanged. Current counts are **599 Formalized / 187 Open / 5 Conditional**. The paper passage and frozen layout/header inputs remain byte-identical to the tested base.

## Authenticated dependency comparison

I streamed the original inherited-input map and independently matched SHA-256 `ec27b997ca1c2a54fc69f7662787e8dd65c7d3ddde87945eb7d5943610dadd00`. It contains 32,851 borrowed artifacts, representing 2,527 project modules with primary compiled objects. I also matched the original strict-results SHA-256 `1b14609024b522cd14e907724928bee75f81a256c9f131bab10344be2d33ad0a` and used its recorded direct-import inventory. None of the changed paths appears among those direct imported project modules or among the larger set of all borrowed project modules. There are no modified or deleted existing Lean paths at all. The recorded configuration and common control paths are unchanged.

This comparison uses the accepted artifact's recorded inventory; it does not treat a cache hit as proof acceptance. The accepted proof and exhaustive-origin review are recorded separately.

## Actual prospective merge

After a bounded, filtered history fetch resolved the isolated checkout's shallow-history boundary, Git found common ancestor `c920366c05d0904ac995f808b89d850b30dac08b`. The actual read-only merge-tree command was:

```text
git merge-tree --write-tree --messages --name-only 9b72de389a0bca559c23b5c757ba918ceeb589ed 0fd6fcdf8cf404ab1b45fd589e537448ea84df43
```

It exited **0**, with no conflicts, and produced tree `2393fd52ace37c2d7850b1cf1d8fb3046f2cb8fa`. The exact output, including its newlines, is preserved in the companion JSON; its SHA-256 is `39e8a2a27aef413ad3930b8d1782546889769abe502f64e9b84f17948bd59826`.

I compared Git blobs and verified that **all 14,850 existing main files** are preserved unchanged in that prospective tree, including peer source and coordination files. Every one of the accepted packet's **18 exported source/control files** also matches both the accepted source commit and the prospective tree exactly. The companion JSON records every exported path, blob ID and SHA-256. This check does not move the accepted proof branch, perform an actual merge, or touch the separately owned Boundary lane.

## Isolated metadata preparation

The metadata checkout was fast-forwarded cleanly to the observed main. All **4,919 prepared files** match its Git blobs. The normal builder's existing read-only checks (`preserved_routes`, `validate_action_inputs`, `validate_source_review`, `add_math_references`, and `fixed_graph`) passed. No page-writing stage, status update, claim change, source edit or mathematical metadata change was made.

The matching JSON is the machine-readable record of this scoped result. Its SHA-256 is `eb94e7e4e8c16e3095a3f922270e854f75d29257110bf31bb803826281e46ff2`.
