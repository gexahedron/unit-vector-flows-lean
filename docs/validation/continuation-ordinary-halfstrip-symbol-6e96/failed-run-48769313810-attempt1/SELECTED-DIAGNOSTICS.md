# HALF22: selected original compiler diagnostics

Run48769313810/1, job149929049755, is a genuine terminal failure at producer4ed81c29 and proofbe884fb1. The original synchronous-elaboration source was copied exactly; this attempt preserves the same missing-declaration and never-executed-proof symptoms. The cause remains unresolved.

The five ranges below are exact timestamp-stripped subsets of the original indexed27,969-byte incremental record (SHA256 `c71537abcb5c8033c053c779577758161d892459ef4d4ed137591010b32f159e`). All four source errors are included; the full original record also contains79 warnings. Full logs and indices remain internal.

## Incremental progress and CentreCovariance diagnostic entry

Original lines919–922; 401 bytes / SHA256 `a03dcc13377ba2fa20ceb14c8405bb04d01775155cd4e36e4803acb022ae2d83`.

```text
✔ [22957/22967] Built JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet (17s)
✔ [22959/22967] Built JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance (32s)
✔ [22961/22967] Built JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReaderCorrectionBound (37s)
⚠ [22963/22967] Building JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance (9.7s)
```

## Original hH unused-variable warning

Original lines924–928; 299 bytes / SHA256 `0dfa79cd74e7ecb5771159741833ad71abec4b1f12af7e2a20fe642bb1e7f69a`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:76:5: Variable name `hH` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hH

```

## First two original proof-body warnings

Original lines930–935; 573 bytes / SHA256 `0f65d6916c17988bb0c8ea8d0a0062b136025e3fd092548054e9af18d4350730`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:100:2: Unused tactic linter: `obtain ⟨r₁, hr₁, B₁, hB₁, hReader⟩ :=
  exists_uniform_actualOffCentre_readerCorrection_bound G φ axes u A C hH` is never executed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:102:2: Unused tactic linter: `obtain ⟨B₂, hB₂, hCoefficient⟩ :=
  exists_originalOrdinary_finiteFirstJet_bound G φ axes u C` is never executed.
```

## Final original unreachable-proof warning

Original lines1234–1236; 204 bytes / SHA256 `068d6e321589cfcdfc0b0a1f99f6375f5c1938e0542af44819245beab46e6b2f`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCentreCovariance.lean:199:2: this tactic is never executed

Note: This linter can be disabled with `set_option linter.unreachableTactic false`
```

## All four downstream errors and terminal build result

Original lines1239–1246; 824 bytes / SHA256 `135e0771c3063ea2fb6cd82004d75d927d1a0998f713a7f27d02ce94c33ac91b`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:200:4: Unknown identifier `exists_originalOrdinary_centreCovariance_bound`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:199:9: Tactic `rcases` failed: `x✝ : ?m.1282` is not an inductive datatype
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:354:4: Unknown identifier `exists_originalOrdinary_centreCovariance_bound`
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean:353:9: Tactic `rcases` failed: `x✝ : ?m.1290` is not an inductive datatype
Some required targets logged failures:
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryCentreCovariance
- JainFirst.Pairwise.NativeContinuationPreglueOrdinaryHalfStripSymbol
error: build failed
```

No failed receipt checker was invoked. Earlier incremental successes provide progress only; the twelve-root fresh and actual-contract acceptance gates remain pending. These findings do not authorize suppressing warnings or changing the original mathematical contracts.
