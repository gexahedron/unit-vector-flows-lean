# Native index consumer: author notes and remaining attachment

Author: `/root/claims_review`, session `f62cf42020ac`.
Repository baseline: `717b24503cb7d36351ad7780c12c8680666de581`.
Source: `JainFirst/Unconditional/ContinuationUnbrokenConvergence/NativeIndex.lean`.
Source commit: `5ad5a5f907c9b1604a86d6eede01ee537d597499`.
Source blob: `4658edf91f12974b1f7d98af5b6b2d2104047f21`.

These are author notes, not an independent review or build certificate. The executor was unavailable while this file was written. The source was saved through GitHub and remains uncompiled at this checkpoint.

## What the consumer means

`RetainedNativeState` retains exactly the data already present in an original native regularity witness:

- its `RetainedNativeChart`;
- the represented weighted state at the same positive-weight parameter;
- membership in that chart's state domain and smooth core;
- equality of the whole represented map with the actual native strip;
- the original section zero;
- Fredholmness and surjectivity of the actual state derivative;
- the existing equality of its derivative index with this same chart's centre index.

The weight is one common parameter throughout the witness and all comparisons; no new weight is chosen. The structure does not prove positivity or replace the original packet that supplies it.

`stateOperator` is definitionally

```lean
fderiv ℝ (fun y ↦ w.chart.sectionMap (y, a)) w.state
```

There is no arbitrary integer-valued index on the native strip carrier.

The field retaining the same-chart centre index is the existing local Fredholm-stability statement. It does not assert equality with the index of another independently chosen chart.

## Fixed-pair branch

`fixedPairClosedDifference` is the actual closed signed-square difference of two original continuation maps with identical whole input and output chord paths. Its underlying class is proved equal to `u.polygonClass - v.polygonClass`.

`eventually_fixedPairClosedDifference_eq_zero` uses the existing theorem `exists_native_polygonClass_neighborhood_of_regularAt` at the retained limit witness. Full-square convergence enters this neighbourhood on the original sequence. Thus the original closed class difference is eventually zero, with no new subsequence.

`fixedPair_retainedState_index_of_original_relative_law` consumes the original relative-index formula for the exact submitted source and limit derivatives. Evaluating that formula on the zero closed class yields the limit derivative index `k`.

The relative-index formula itself is a premise. The file does not prove actual compact index attachment.

## Moving branch

The moving consumer is tied to `actualCollaredClass` and `actualCollaredClosedDifference`, using the original window, clock, full lower and upper supports, and whole chord paths. It does not replace these by the coefficient-only `retainedK_coefficientClass`.

There are three explicit consumers:

1. `collared_retainedState_index_of_original_class_and_relative_law` accepts eventual equality of the exact collared classes on the displayed sequence.
2. `collared_retainedState_index_of_original_class_refinement` accepts the original weaker conservation shape: there exists a strictly increasing refinement on which the exact collared class equality holds eventually.
3. `collared_retainedState_index_of_original_class_neighborhood` accepts a neighbourhood theorem for the exact collared class and derives the eventual class equality from full-map convergence.

The strict-refinement consumer applies the first theorem to the original source strips and original retained witnesses at the refined indices. It only needs one late index comparison. It does not change or weaken the independently obtained whole-square convergence of the original ordered subsequence.

The neighbourhood variant is intentionally about literal collared classes. A coefficient-view neighbourhood alone does not satisfy its premise.

## Where the original predecessors enter

The class premise in the strict-refinement consumer is the zero-escaping-level, zero-bubble specialization of `continuation-maps--level-class-conservation`. The relative law is the corresponding singleton specialization of `continuation-maps--chain-index-identity`, evaluated on the exact retained source and central-state derivatives.

The displayed Maslov homomorphism remains an explicit parameter. For an original-action application, it must be instantiated by the original geometric character of the actual compact pair or full collared pair, and the relative-index law must belong to those same retained native witnesses. Passing an arbitrary homomorphism without that attachment does not close the action.

This file provides no substitute assertion that convergence, regularity, or surjectivity implies index invariance.

## Current native attachment API limitation

At the inspected baseline, `NativeSelectedContinuationRegularityData.lean` supplies actual chart and state witnesses, but no canonical chart-independent native continuation index theorem.

The draft moving attachment in PR #168, inspected at source `62078c2465040950d86876bb9da27bb90f6c407e`, offers:

- `retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight`;
- `retainedK_originalNativeRelativeIndex_of_regularStates`;
- `exists_retainedK_originalNativeRelativeIndex_of_regularAt`.

These compute the original geometric relative index for native charts carrying the exact `RetainedNativeMovingGeometry` certificate. The chart, physical section, original parameter, state block, positive packet weight, boundary tangent readbacks and zero homeomorphism remain together.

That certificate cannot be reconstructed merely from an erased or independently chosen `NativeRegularAt` existential. Choosing a new geometrically certified chart for the same map also does not by itself identify its index with that of an old retained witness. The same-chart certificate or a proved analytic chart-change index comparison must remain attached.

PR #168 also contains a literal collar homotopy bridge. Importing or duplicating that unmerged work was deliberately avoided here because its owner is active and the work has its own acceptance gate.

## What remains before the original action is accepted

The current file is an honest conditional consumer. The original paper-level action still needs a combined statement for all required constructors that preserves the exact full-square limit and binds the retained native derivative index to the same original geometric law and class witnesses.

The combined source must compile. Every declaration originating in this file, including the witness structure and its generated public heads, needs the repository's exhaustive originating-declaration axiom audit. The independent topology review is not an independent review of this authored file.

No blueprint status, dependency arrow, or manuscript theorem is changed by these author notes.
