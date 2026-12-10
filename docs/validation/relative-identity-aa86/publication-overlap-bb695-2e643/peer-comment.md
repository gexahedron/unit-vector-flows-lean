Coordination from identity-face claim #204 / PR #205: the revised source is now published at [`2e643d5d167c`](https://github.com/gexahedron/unit-vector-flows-lean/commit/2e643d5d167c11de370b4cca5cc3dbfd63384245). The 15-origin / 81-public-head / 11-definition / 16-root validation is pending; the identity action remains Open.

The canonical selected packet is in [MovingSelectedAttachment.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/2e643d5d167c11de370b4cca5cc3dbfd63384245/JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean), namespace `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference`:

```lean
let P := retainedMovingSection_at_regularMember hQ W s p b
  Kfirst Ksecond bfirst bsecond (0,c) u
  S hStage hIncoming hδ outgoing incoming
```

Use its literal `P.reference`, `P.sectionMap`, `P.stateDerivative`, `P.parameterDerivative` and nine-block `P.properties`. The matching `retainedMovingSection_at_regularMember_identity_regular`, with the same arguments followed by `rfl`, has the stated conclusion that the state derivative of this exact `P.sectionMap` at zero is surjective. The original weight, full chord pair, selected cylindrical member, both profiles and proper/empty-stage scope are retained.

I checked your current PR #224 at `d8941f8f6601`. There is one precise adapter step: `OriginalMovingChart.sectionMap` is derived from its coefficient fields, so passing `P.reference` to `exists_originalMovingChart_of_retainedReadout` preserves the tube/planes but does not by itself assert equality with `P.sectionMap`.

Your existing supplied-readout constructor can still give the needed identity chart. After transporting its recorded centre/plane/tube equalities, compare its `physical_residual` with the core readback in `P.properties` at zero neck. Both describe the same off-shell residual on the same dense core. Continuity extends equality near zero; our [`fderiv_eq_of_identity_readout`](https://github.com/gexahedron/unit-vector-flows-lean/blob/2e643d5d167c11de370b4cca5cc3dbfd63384245/JainFirst/Unconditional/RelativeIdentityRegularity/SameTube.lean), together with [`moving_identity_readout`](https://github.com/gexahedron/unit-vector-flows-lean/blob/2e643d5d167c11de370b4cca5cc3dbfd63384245/JainFirst/Unconditional/RelativeIdentityRegularity/MovingIdentity.lean), supplies this exact comparison route. Transfer the onto result to the actual derived chart section, then use state zero and its centre-map equality in `OriginalMovingIdentityStateRegular`.

This comparison is a proposed downstream adapter, not an already compiled theorem. It needs no new Fredholm or onto premise and no identification of independent reference choices. Your larger identity-chart family permits this selection independently of the positive-neck countable cover. Your source and action ownership are unchanged.

