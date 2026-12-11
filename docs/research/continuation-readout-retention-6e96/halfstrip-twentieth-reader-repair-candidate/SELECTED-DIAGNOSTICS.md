# HALF19: selected original diagnostics

These are exact, bounded excerpts from the original indexed incremental log for run48748032026/1, job149856497887, proofb2985e75. Timestamp removal is the only transformation inside each fenced block. Full original logs and the original inventory remain internal. The job failed before fresh owned acceptance; no receipt checker was invoked.

## Exact reported rewrite target

Original decoded job lines 916–919:

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:105:50: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  L b - L H₀
in the target expression
  L a + (roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)) (L b - L H₀) = L (a + J (b - H₀))
```

## Exact dependent local types and transparency error

Original decoded job lines 932–954:

```text
y : D → ↑UnitSphere := S.tube (z, 0)
B : TangentSpace Iₛ (S.tube (z, 0)) ≃L[ℝ] D → EuclideanSpace ℝ (Fin 2) := S.tube_frame z 0 h0
L : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] D → Vec3 := mfderiv% ι y
a : TangentSpace Iₛ (S.tube (z, 0)) := ((mfderiv% fun q => S.tube (q, 0)) z) (1, 0)
b : TangentSpace Iₛ (S.tube (z, 0)) := ((mfderiv% fun q => S.tube (q, 0)) z) (0, 1)
H₀ : TangentSpace Iₛ y := chordVectorField P z.2 y
J : TangentSpace Iₛ (z.2, y).2 →L[ℝ] TangentSpace Iₛ (z.2, y).2 := P.complexStructure.tangentEndomorphism (z.2, y)
hX : (spatialAmbientHeightField D axes) (ι y) = L H₀
hJ :
  ∀ (v : D → EuclideanSpace ℝ (Fin 2)), (roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)) (L v) = L (J v)
hz0 : z + (0, 0) = z
⊢ L a + (roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)) (L b - L H₀) = L (a + J (b - H₀))

Note: The target expression is not type-correct under the `implicit` transparency level, which may have triggered the failure. This is usually caused by unfolding of semireducible definitions in prior tactic steps. Use `set_option linter.tacticCheckInstances true` to investigate the source of the issue.
Full error:
  Application type mismatch: The argument
    a
  has type
    TangentSpace Iₛ (S.tube (z, 0))
  but is expected to have type
    D → EuclideanSpace ℝ (Fin 2)
  in the application
    L a
```

## Exact fatal unused-instance and deprecated-alias warnings

Original decoded job lines 955–963:

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:224:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientReaderCorrection_eq_physical`:
  [DecidableEq E]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq E] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:296:36: `ContinuousLinearMap.zero_apply` has been deprecated: Use `zero_apply` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.zero_apply` to `zero_apply x`).
```
