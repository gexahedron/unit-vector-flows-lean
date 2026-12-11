# Retained-target retry1: selected original diagnostics

These exact selected excerpts come from the original indexed incremental record for run48751044870/1, job149866586434, proofc1645c74. Timestamp removal is the only transformation inside the fenced blocks. The first eight-line block is repeated identically at original lines950–957; one exact copy is included here. The complete job, incremental record and inventory remain internal.

## Exact first captured-model binder error block

Original decoded job lines 942–949:

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:119:27: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:119:38: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:120:27: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:120:38: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:121:17: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:121:45: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:122:15: Unknown constant `D✝`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:122:15: Unknown constant `D✝`
```

## Exact missing endpoint namespace names and dependent rcases failure

Original decoded job lines 958–965:

```text
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:312:17: Unknown identifier `EndpointEndJets`

Note: It is not possible to treat `EndpointEndJets` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:395:4: Unknown identifier `exists_restrictedAutonomousRealization`
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:394:9: Tactic `rcases` failed: `x✝ : ?m.2061` is not an inductive datatype
error: JainFirst/Pairwise/NativeCompactAutonomousRetainedFredholm.lean:435:17: Unknown identifier `EndpointEndJets`

Note: It is not possible to treat `EndpointEndJets` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

The original log records RadiusRestriction built successfully in5.6s before RetainedFredholm failed. This incremental progress does not grant fresh-owned acceptance. No readable checker was invoked on this failed producer.
