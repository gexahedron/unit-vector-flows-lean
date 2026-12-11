# One bounded hGeo fallback, held pending the actual 5cd result

This is source-only analysis. No new Lean candidate, source edit, limit change, workflow or compiler run is prepared or activated by this note.

## Proposed proof boundary

If the actual 5cd diagnostic still identifies the final hGeo conversion, the smallest next source trial is to stop the existing fully specified core application after hT, bind the resulting implication as a local have, and apply that local implication to hGeo in the next tactic:

```lean
have hOnto := retained_moving_section_surjective_of_geometricFredholm
  -- all exact current named and positional arguments, ending with hT
exact hOnto hGeo
```

In the actual source this means moving the existing final hGeo token from the end of the have application to the final exact, while retaining the current explicit δ/planes/Z assignments and every other argument. The literal section, same-section Fredholm hypothesis, theorem statements, instances, diagnostics and resource limits stay unchanged. No source with this edit has been created.

## Primary-source reason for the boundary

The pinned compiler is Lean v4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Its application finalizer synthesizes the application's instance metavariables after all supplied arguments have been elaborated (App.lean:638–657). When hGeo is the final supplied argument, its expected-type conversion occurs before that finalization. Ending the application after hT instead finalizes the specialization first.

The normal have tactic expands to a refine_lift containing a have term (Init/Tactics.lean:941–943). The tactic term elaborator finalizes synthetic metavariables, using non-postponing behavior by default, before returning to the next tactic (Elab/Tactic/ElabTerm.lean:24–52, 200–210). The ensuing exact therefore applies an already-established local implication, rather than still specializing the long theorem application while checking hGeo.

Binders.lean:754–779 explicitly explains that unresolved synthetic opaque metavariables can cause definitional equality to unfold many declarations before failing; its have elaborator resolves postponed type elaboration before elaborating the value. That is a compiler-source justification for testing an earlier completed specialization boundary, not evidence that a particular unresolved metavariable caused this failure.

Exact immutable source URLs, blob identities where enumerated by the provider, and bounded excerpts are recorded in primary-source-excerpts.json. The same pinned source assigns have nondependent let behavior; it does not alter the asserted proposition.

## What the original diagnostic establishes

The original 1d log is 37,051 bytes with SHA256 9544c5cbef3804f660b4a5e6d7d4954ec1077add2dd24c1f700413a7109789bc. It times out at the final hGeo argument at 6,000,000 heartbeats. The second diagnostics block records extensive background/projection/coercion reduction. These counters are not a time profile and do not identify a particular unequal dictionary or synthetic metavariable. The current 5cd trial already fixes δ, planes and Z explicitly; it may remove the need for any fallback.

## Record-elimination observation

MovingReferenceReadout.background is a plain structure field at NativeRelativeContinuationSectionMovingReference.lean:134. The defining source is Git blob 7d0c34c4d37c88e4560ad8f96c42da9d87fead75, SHA256 51b133d2b9cf42565a089b6179828adac8cd1504fb458f286d31a048a2bcd54a. RetainedMovingReferenceReadout is an abbreviation specializing this same structure (MovingReferenceSelected.lean:136, blob 6f31073c71154ae43548fc1d2131dcb71d443e7a). Packet reference is also a field.

Thus eliminating the packet and then its retained reference could replace those repeated projections by existing local fields. It would not execute a new reference producer or replace its witness. It would, however, require a more invasive dependent proof-body restructuring and does not follow merely from the counters. The counters do not show that a computed background constructor is being repeatedly rerun: background is a projection. This secondary direction remains research only.

## Decision boundary

First read the actual 5cd source-bound error and counters. If they still end at hGeo, independently review the tiny application-boundary diff before any trial. If the failure moves or becomes a concrete type mismatch, use that actual evidence instead. A staging failure may simply expose the same conversion with fully resolved arguments; neither successful elaboration nor unchanged mathematical meaning implies the complete seven-origin Audit has passed.
