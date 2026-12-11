# HALF25 original terminal failure — selected compiler contexts

Status: actual incremental source-build failure. This is a bounded diagnostic handoff, not fresh acceptance.

- Source: `04c00357666daeab835f882ca5885b16662fd8d5`.
- Producer: `5dadceee98af002a6a51f30429a22fdbfe61508c`; run `48790501798`, attempt `1`, job `150001969608`.
- Original completed job: 197956 bytes, SHA256 `f8d293736ad068e8ccdd8aa77b8de2aa0dae240cbbf5171cbe68a0c9976c2ca3`.
- Exact indexed incremental record: 3742 bytes, SHA256 `0806bee17ab3ad635bf09532fd7824096570ed7fdb5c7db0a1974bf38add9e78`; original job lines 942–980.
- Recovery removes only the original Actions timestamp prefixes and restores the final newline; the entire incremental record matches its original printed index entry.

## Negative-side N norm-bound application mismatch, complete diagnostic

Original job lines 944–960; 702 bytes; SHA256 `d3aebf87872d092a0caa30592099e43cf041825a92ce619dd2635071728f9dd6`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:282:51: Application type mismatch: The argument
  hNSize
has type
  ‖N z‖ +
      @norm (ℝ × ℝ →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → EuclideanSpace ℝ (Fin 2))
        ContinuousLinearMap.hasOpNorm (fderiv ℝ N z) ≤
    B
but is expected to have type
  ‖N z‖ + @norm ?m.3063 SeminormedAddGroup.toNorm ?m.3065 ≤ B
in the application
  LE.le.trans (le_add_of_nonneg_right (norm_nonneg ?m.3065)) hNSize

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 44
  Real.instOne ↦ 12
  Real.instZero ↦ 156
  Real.instLE ↦ 4
```

## Positive-side N norm-bound application mismatch, complete diagnostic

Original job lines 961–977; 702 bytes; SHA256 `302e72460ad350314241bf436b226bade73a9ff2da41a752a463dd2b677e2b2b`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:442:51: Application type mismatch: The argument
  hNSize
has type
  ‖N z‖ +
      @norm (ℝ × ℝ →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → EuclideanSpace ℝ (Fin 2))
        ContinuousLinearMap.hasOpNorm (fderiv ℝ N z) ≤
    B
but is expected to have type
  ‖N z‖ + @norm ?m.3160 SeminormedAddGroup.toNorm ?m.3162 ≤ B
in the application
  LE.le.trans (le_add_of_nonneg_right (norm_nonneg ?m.3162)) hNSize

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 44
  Real.instOne ↦ 12
  Real.instZero ↦ 156
  Real.instLE ↦ 4
```

The only source-error headers identify the two `hNSize` applications at lines 282 and 442. Both earlier explicit `hMValue` sites are present in the exact copied source and are not diagnosed in this run. This observation does not imply whole-package acceptance. The final build-failed footer and runner/process lines remain internal; no other error or warning is omitted. All 17 copied source/configuration/manifest/parser records match their immutable public source pins. Step 14 failed; readable collection/upload and checkpoint preservation/package/upload steps 15–19 succeeded. No failed receipt checker was invoked.
