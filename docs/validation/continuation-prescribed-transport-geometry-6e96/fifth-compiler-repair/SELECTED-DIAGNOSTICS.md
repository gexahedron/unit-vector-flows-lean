# Geometry4 selected original diagnostics

Original run 48795775749/1, job 150020417055, producer 85baed594dcc1031637ef63a97754009d04a16a2, immutable proof 39cb731d29430de67108e8991aab37f0f5827302. Step14 failed; collection, readable upload, progress preservation, packaging and checkpoint upload all succeeded. These are source compilation diagnostics, not a collector/parser failure.

Only the selected literal contexts below are copied, with GitHub timestamps removed. Line positions refer to the complete original job. The original full job, complete incremental record, index, archive and inherited data remain internal. The warning is fatal under the existing --wfail build; no checker was invoked.

## Observed incremental successes before the failing owners

Original lines 976–978; 266 bytes; SHA256 df66f08365546f2c598a68b294dadab36e6f76de57357293d8bda3ba2fe2d949.

```text
✔ [22737/22747] Built JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrameGauge (9.8s)
✔ [22739/22747] Built JainFirst.Pairwise.NativePrescribedTransportFrameGauge (26s)
✔ [22741/22747] Built JainFirst.Pairwise.NativePrescribedTransportHamiltonianGauge (16s)
```

## Negative frame equality actual-versus-expected types

Original lines 981–992; 696 bytes; SHA256 cc2697a5c381fa0e9fb6dbb89a9973c45d062f3066b75293929771d1a217e37b.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:362:4: Type mismatch: After simplification, term
  frame_beyond T R hR d z hz hzR
 has type
  @Eq M₃ (((T.spliced.field R ⋯).matrix d) (stripParameter z.1, chordParameter z.2))
    (T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + R), chordParameter z.2) *
      T.spliced.leftAlign R ⋯ d)
but is expected to have type
  @Eq M₃
    ({ toFun := fun q d => ((T.spliced.field R ⋯).matrix d) q, continuous_toFun := ⋯ }
      (stripParameter z.1, chordParameter z.2) d)
    (T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + R), chordParameter z.2) *
      T.spliced.leftAlign R ⋯ d)
```

## Positive frame equality and compiler visibility note

Original lines 993–1007; 813 bytes; SHA256 3d4b8e44b46cc150936100e4e6674ccf89f2fb52242e32c7d361cd566a646751.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:543:4: Type mismatch: After simplification, term
  frame_beyond T R hR d z hz hzR
 has type
  @Eq M₃ (((T.spliced.field R ⋯).matrix d) (stripParameter z.1, chordParameter z.2))
    (T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + -R), chordParameter z.2) *
      T.spliced.rightAlign R ⋯ d)
but is expected to have type
  @Eq M₃
    ({ toFun := fun q d => ((T.spliced.field R ⋯).matrix d) q, continuous_toFun := ⋯ }
      (stripParameter z.1, chordParameter z.2) d)
    (T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + -R), chordParameter z.2) *
      T.spliced.rightAlign R ⋯ d)

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 1
```

## Fatal deprecated alias warning in the completed-operator owner

Original lines 1010–1013; 282 bytes; SHA256 3a43c1ebf35a0efea28192ecb4b04090b31f69fdb9b2b9cfa9e72247d870f964.

```text
warning: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:196:42: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead

Hint: Replace the deprecated name:
  S̵e̵t̵.̵m̵e̵m̵_̵s̵e̵t̵O̵f̵_̵e̵q̵m̲e̲m̲_̲o̲f̲P̲r̲e̲d̲_̲e̲q̲
```
