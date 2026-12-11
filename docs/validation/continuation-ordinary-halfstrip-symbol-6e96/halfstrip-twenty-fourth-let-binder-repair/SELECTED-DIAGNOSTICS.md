# Half-strip repair23 — selected original compiler diagnostics

Producer run 48777892860, attempt 1, job 149958414169. Proof source `8dddffece033baa3b6cf47bc745d049c7b8df4d6`; controller `db1185ff17bc50fdc5777ca67b43e3b01187a7e6`.

The actual failed step is **14 — Incremental build and scoped fresh checks**. Readable collection and upload succeeded separately. This is a failed compiler run, with 50 source errors and 0 source warnings; no receipt verifier was invoked and no proof acceptance is claimed.

Five exact representative contexts are selected from the 50 source errors: the first and last negative-side errors, the first positive-side error, the distinct hz mismatch, and the last positive-side error. The other repetitive contexts remain internal. CentreCovariance has a successful incremental build line; this grants no package acceptance.

## Selected context 1

Original decoded-job lines 930–938; incremental lines 7–15. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:249:58: Application type mismatch: The argument
  z
has type
  FramedSectionAt K δ lower upper lowerBrane upperBrane input (↑o) TN.coefficients
    (negativeBreakingPreglue coordinates w u R)
but is expected to have type
  ℝ × ℝ
in the application
  stripMap (negativeBreakingPreglue coordinates w u R) z
```

## Selected context 2

Original decoded-job lines 1137–1145; incremental lines 214–222. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:277:20: Application type mismatch: The argument
  z
has type
  FramedSectionAt K δ lower upper lowerBrane upperBrane input (↑o) TN.coefficients
    (negativeBreakingPreglue coordinates w u R)
but is expected to have type
  ℝ × ℝ
in the application
  M z
```

## Selected context 3

Original decoded-job lines 1146–1154; incremental lines 223–231. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:403:58: Application type mismatch: The argument
  z
has type
  FramedSectionAt K δ lower upper lowerBrane upperBrane (↑i) output TP.coefficients
    (positiveBreakingPreglue coordinates w u R)
but is expected to have type
  ℝ × ℝ
in the application
  stripMap (positiveBreakingPreglue coordinates w u R) z
```

## Selected context 4

Original decoded-job lines 1183–1191; incremental lines 260–268. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:412:60: Application type mismatch: The argument
  hz
has type
  ℝ × ℝ → D → EuclideanSpace ℝ (Fin 2)
of sort `Type` but is expected to have type
  ?m.2686 ∈ openStrip
of sort `Prop` in the application
  ambient_translatedDifference_contDiffAt (positiveBreakingPreglue coordinates w u R) u.map
    (TP.preglue_at.at_length R hR).smooth u.smooth (-R) hz
```

## Selected context 5

Original decoded-job lines 1372–1380; incremental lines 449–457. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:435:20: Application type mismatch: The argument
  z
has type
  FramedSectionAt K δ lower upper lowerBrane upperBrane (↑i) output TP.coefficients
    (positiveBreakingPreglue coordinates w u R)
but is expected to have type
  ℝ × ℝ
in the application
  M z
```

The complete original job, incremental, index, archives and all unselected records remain internal. The accompanying binding records their exact size and hash, the original terminal identities and immutable source pins. Action #213 remains Open.
