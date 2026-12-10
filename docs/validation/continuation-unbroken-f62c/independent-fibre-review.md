# Independent review: convergence in the retained native index fibre

Reviewer: `/root/claims_review`, session `f62cf42020ac`.
Author of the reviewed file: `/root/gap_audit`.
Reviewed file: `JainFirst/Unconditional/ContinuationUnbrokenConvergence/Fibre.lean`.
Reviewed final source commit: `e7c54b6790575c1a2bfa66297c2870b82696335d`.
Reviewed final source blob: `82bf9a636266300a3b08b90bdef302e61d5dbc69`.
Intermediate tactic repair: commit `6990cc176ee5299bac8c8890b6b03ce406e04c32`, blob `a6db451fb5c39f02e2276d2230179d7748745d21`.
Initial full review: commit `e4b502debccfc601a885943f6fccf48fb4d76278`, blob `e41dca46fe396844a801803aebf2932599a2eddc`.
Imported `NativeIndex.lean` blob inspected: `4658edf91f12974b1f7d98af5b6b2d2104047f21`.

## Decision and evidence boundary

No mathematical or original-object fidelity blocker was found in the conditional fibre convergence statements. The file correctly combines the displayed original retained-state index conclusions with convergence of the identical native maps.

This is an independent source review of Fibre, which I did not author. I authored NativeIndex; this document does not supply independent acceptance for that imported file.

The source is uncompiled at this review checkpoint. No successful Lean build, exhaustive axiom audit, or current-head integration result is asserted. The local executor returned after a reset, but the prior checkout was absent and no Lean executable was available. CI remained the intended validation route.

## Carrier and witnesses

`RetainedIndexFibre` is a subtype of the original `ContinuationStrip` type at the same family member, parameter, boundary tracks, full input/output paths and weight. Membership is witnessed by an actual `RetainedNativeState` whose literal state derivative has index `k`. It is not defined by a freely supplied integer-valued index function.

`retainedIndexPoint` preserves the submitted native strip by definition. It retains the submitted witness for the membership proof, and its value is proved equal to the original strip.

`nonempty_retainedNativeState_iff_nativeRegularAt` faithfully repackages all fields of the existing native regularity predicate: exact chart, state domain, smooth core, full map readback, section zero, Fredholm derivative, same-chart centre index and surjectivity.

This is consequently a fibre of native strips with retained regular-state witnesses. Surjectivity is part of that existing witness. Applying it to a required paper problem still needs the original selected regular member to provide those witnesses; the file does not establish such regularity at every arbitrary family parameter.

An existential retained-index fibre also does not by itself prove a chart-independent classification of every native map by one integer. That identification remains with the original analytic index attachment. The convergence theorems work with the same explicitly submitted witnesses throughout and do not infer equality between independent charts from topology.

## Existing index-one predicate and the caller-index interface

I inspected `ContinuationClassLocalConstancy/Consumer.lean` on main `b8a70fa9593ce6608692b0c32701b776537c02a9`, blob `f13e9b08c059080cb008d6d8632e643c1731b7cd`. Its `HasRetainedIndexOneWitness` predicate has exactly the same chart, state, state-domain membership, core membership, full-map equality, zero, Fredholmness, same-chart centre index, surjectivity and derivative-index-one fields as the new fibre's membership at `k = 1`.

Thus packing or unpacking those fields gives the logical equivalence with that already used retained-witness predicate. It adds no analytic hypothesis. This observation does not identify the predicate with an unrelated integer-valued index function.

The final source adds `retainedIndex_iff_index_of_nativeRegularAt_and_readback`. For one identical native strip, it assumes that every retained witness's literal state derivative reads back to the caller's existing index value. Native regularity supplies a witness. Equality transitivity then proves equivalence between retained index membership and equality of the caller's index with `k`.

That theorem is mathematically correct and keeps the necessary readback obligation explicit. It does not prove that obligation, replace the actual derivative by an assigned integer, or establish chart independence. The caller-index carriers in `NativeContinuationCountColumns` and `ContinuationLimitUniqueness/Native` still need this same-operator identification when used with the new fibre.

Independent source comparison confirmed that, relative to the intermediate repaired source, the final file changes only this one theorem and explanatory docstrings. The existing conditional convergence proofs are unchanged.

## Topology

`retainedIndexFibreTopology` is induced by the literal compactified map readout. No chart is selected to define the topology, and no quotient by translation is introduced.

The induced topology is the mathematical restriction of the original native map topology to this subtype: the subtype topology first induces along `Subtype.val`, and the native topology then induces along `u ↦ u.map`. The induced-composition identity (`induced_compose`) identifies this with the displayed single induced topology along `q ↦ q.val.map`. At index one, transporting the logically equivalent membership predicate therefore also retains the already used native subspace topology. The convergence equivalence follows from the neighbourhood formula for an induced topology and the filter comap characterization. Injectivity of a chart map and differential information are not needed for this topological implication.

The lift from map convergence only packages original source strips and the original limit into the fibre after their actual retained derivative indices have been established. The sequence and limit maps remain identical.

## Joint fixed-pair and moving consumers

The fixed-pair theorem applies the imported original relative-index consumer to the exact source and limit witnesses. It obtains the limit derivative index `k`, then lifts the original whole-square map convergence to the fibre.

The moving theorem uses the exact `actualCollaredClass` and `actualCollaredClosedDifference`, retaining the window, clock, full lower and upper supports, full ends and common weight. Its class-conservation premise permits a strictly increasing refinement, as the original predecessor does.

That refinement is used only to establish the limit's scalar index. The displayed fibre convergence conclusion retains the original supplied sequence, not the class refinement. This correctly matches the original ordered-subsequence convergence proved in the topological modules.

## Current-source API check

The referenced declarations and argument shapes agree with the inspected finalized NativeIndex source. The original `NativeRegularAt` conjunction has precisely the fields repackaged by the new equivalence. The subtype and existential constructors preserve those actual objects.

The initial source used a trailing sequential `rfl` after rewriting in `tendsto_retainedIndexFibre_iff_maps`. Since rewriting may already close the definitionally reflexive equivalence, I recommended the robust form:

```lean
rw [nhds_induced, tendsto_comap_iff] <;> rfl
```

The author published exactly that one-line repair at the intermediate source commit above. Independent readback confirmed that intermediate source was byte-for-byte identical to the initially reviewed source apart from the requested repair. The final source retains the repair and adds the explicit caller-index interface reviewed above. This review includes the final source.

This was a source-level precaution, not observed compiler output. Actual elaboration and imports remain subject to the build.

## Original-action obligations remain explicit

The supplied Maslov homomorphism must still be bound to the original geometric character of the actual compact or full collared pair. The relative-index law must hold for the same retained source and limit derivatives at the original weight.

For moving strips, the collared class-conservation premise must come from the original collared/capped class theorem on the actual matched central level. The main coefficient-view local-constancy theorem cannot silently replace it.

In particular, the draft native moving index attachment in PR #168 retains a same-chart geometry certificate. Neither this fibre construction nor its induced topology supplies that certificate for an independently chosen regularity witness.

The file is an honest joint conditional consumer. Full acceptance of `continuation-maps--unbroken-limit-convergence` still requires the all-required-problem provider binding, successful compilation and exhaustive axiom evidence, and independent acceptance of the imported index consumer. No original dependency arrow or manuscript statement should be changed on the basis of this review alone.
