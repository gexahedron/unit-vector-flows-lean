# HALF24 final signed symbol: selected original failure contexts

These literal excerpts are from the original completed job149981376734 for run48784544033/1, proof845467aaed3c4914935bd5e161bb617ae340d8fa. Only timestamp prefixes were removed; every range occurs in the exact original indexed incremental record. Commands, full raw records, indices and archive payloads are excluded.

## Negative-side norm-bound application mismatch, complete diagnostic

Original job lines919–935; 702 bytes, SHA256 `63845fc9b668bffb080814b16b7a4d0c6048e3f6389cec7b5e25e5b40508ced2`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:280:51: Application type mismatch: The argument
  hMSize
has type
  ‖M z‖ +
      @norm (ℝ × ℝ →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → EuclideanSpace ℝ (Fin 2))
        ContinuousLinearMap.hasOpNorm (fderiv ℝ M z) ≤
    B
but is expected to have type
  ‖M z‖ + @norm ?m.3035 SeminormedAddGroup.toNorm ?m.3037 ≤ B
in the application
  LE.le.trans (le_add_of_nonneg_right (norm_nonneg ?m.3037)) hMSize

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 44
  Real.instOne ↦ 12
  Real.instZero ↦ 156
  Real.instLE ↦ 4
```

## Positive-side norm-bound application mismatch, complete diagnostic

Original job lines936–952; 702 bytes, SHA256 `7423cbda5cb93bb7cce65b9400f541193ec4af13d937bfa28c7faf0434791864`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:440:51: Application type mismatch: The argument
  hMSize
has type
  ‖M z‖ +
      @norm (ℝ × ℝ →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → EuclideanSpace ℝ (Fin 2))
        ContinuousLinearMap.hasOpNorm (fderiv ℝ M z) ≤
    B
but is expected to have type
  ‖M z‖ + @norm ?m.3132 SeminormedAddGroup.toNorm ?m.3134 ≤ B
in the application
  LE.le.trans (le_add_of_nonneg_right (norm_nonneg ?m.3134)) hMSize

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 44
  Real.instOne ↦ 12
  Real.instZero ↦ 156
  Real.instLE ↦ 4
```

Only two application type mismatches remain in the final signed symbol owner. No acceptance follows from the reduced diagnostic count.

The actual build failed while later collection/preservation succeeded. No failed receipt checker, budget increase or source acceptance is claimed.
