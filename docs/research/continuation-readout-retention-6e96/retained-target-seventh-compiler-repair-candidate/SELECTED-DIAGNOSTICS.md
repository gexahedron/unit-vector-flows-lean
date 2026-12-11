# Retained6 selected original diagnostics

Original run 48802392531, attempt 1, job 150043600392 is terminal **failure** at the actual incremental build/fresh step. Proof `8067050feeb75d5d8d24169067009da09490b031`, producer `f68ba66a1527265f68e206c60433b79e2576c7ba`. The collector and preservation steps succeeded; this is a source/compiler failure, not a collector-prefix failure.

## Exact selected error context

The following six lines are original completed-job lines 1031–1036, with only the GitHub timestamp prefix removed. They are a proper subset of the original 2,986-byte incremental record; the command, full incremental log, full job, original index and archive remain internal.

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:284:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (12000000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:389:8: (kernel) unknown constant '_private.JainFirst.Pairwise.NativeCompactAutonomousRetainedFredholm.0.JainFirst.Pairwise.NativeCompactAutonomousRetainedTarget.exists_restrictedAutonomousRealization'
```

The first diagnostic is at the documentation/declaration boundary of private `exists_restrictedAutonomousRealization` (source lines 284–286). The later public packet theorem reports that same private constant as unknown. This identifies the observed failure and its subsequent dependency error; it does not localize the timeout to a particular proof expression or establish a repaired elaboration.

No budget, source, audit or receipt guard is changed by this evidence packet. No receipt checker was invoked on this failed run. The original source still sets `maxHeartbeats 12000000` and `synthInstance.maxHeartbeats 240000`.
