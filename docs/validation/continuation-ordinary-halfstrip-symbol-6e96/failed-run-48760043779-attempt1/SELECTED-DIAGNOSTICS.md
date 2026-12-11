# HALF21: selected original CentreCovariance and final-symbol diagnostics

Run48760043779 attempt1, job149897307707, is terminal failure at source `3df4c21c7ce80f8ea40f7089e986357963af2ff8`. The required failed-target list names both CentreCovariance and HalfStripSymbol. The original source diagnostic census is79 warnings in CentreCovariance and4 errors in HalfStripSymbol. Repeated never-executed-tactic output is omitted here; the full original job and exact27,966-byte indexed incremental record remain internal.

## Original unused hypothesis warning

Original lines915–918; 298 bytes / SHA256 `adb5f53a508d38757ec64cb436440e9df6152b8d611be31db7065a390ae9f8e3`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:75:5: Variable name `hH` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hH
```

## First never-executed reader-bound tactic

Original lines921–922; 257 bytes / SHA256 `cfdfcc6d2f9b31212b1fe3f8aff5c4a7ea9c633b67ebb16db2b82600b2cb6e92`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:99:2: Unused tactic linter: `obtain ⟨r₁, hr₁, B₁, hB₁, hReader⟩ :=
  exists_uniform_actualOffCentre_readerCorrection_bound G φ axes u A C hH` is never executed.
```

## Second never-executed coefficient-bound tactic

Original lines925–926; 236 bytes / SHA256 `e20b2d3208ff82bc2abdf391be715332147687378755710beb9874e88ce6f42d`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:101:2: Unused tactic linter: `obtain ⟨B₂, hB₂, hCoefficient⟩ :=
  exists_originalOrdinary_finiteFirstJet_bound G φ axes u C` is never executed.
```

## Original unreachable-tactic warning

Original lines1111–1111; 119 bytes / SHA256 `e0ca066ee2e76520b2ab0fc1ac60284ffa46cb2cda06c522de1a41c47e1c3577`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:99:2: this tactic is never executed
```

## Final unreachable-tactic warning

Original lines1225–1225; 120 bytes / SHA256 `adfe31ec8f76f6ebbead63d701fc58d932ec452d7142d5fa71ab63dbded4f233`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:198:2: this tactic is never executed
```

## All four final symbol errors and both required failed targets

Original lines1230–1236; 804 bytes / SHA256 `e218d794993d3fdb1f5ecb7d53fa65f1a6e29d0915945b7f93b0ac735dfa1fe0`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:200:4: Unknown identifier `exists_originalOrdinary_centreCovariance_bound`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:199:9: Tactic `rcases` failed: `x✝ : ?m.1282` is not an inductive datatype
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:354:4: Unknown identifier `exists_originalOrdinary_centreCovariance_bound`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:353:9: Tactic `rcases` failed: `x✝ : ?m.1290` is not an inductive datatype
Some required targets logged failures:
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol
```

The current source and warning-as-error behavior must be reviewed together. This evidence checkpoint makes no cause claim, source repair, fresh-audit acceptance or checker invocation. ReaderCorrectionBound, ResidualCovariance and AmbientJet had incremental build rows only; all original targets and proof contracts remain required.
