# HALF18 selected original diagnostic contexts

These are only the three observed Reader diagnostic contexts from failed original run48740061464/1, job149829818857. The complete original job and incremental log remain internal. Timestamp prefixes alone were removed; each selected block is byte-identical to the indexed original incremental record. No successful fresh/audit acceptance or checker invocation is claimed.

## Line101: actual change target

Original full-job lines899–914; selected UTF-8 bytes1102; SHA256 `6599202f48d80275628d10b9a33e68aedba3cbc89ca6349b89d51c0ce9e8a6bd`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:101:2: 'change' tactic failed, pattern
  L a +
      (roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)) (L b - (spatialAmbientHeightField D axes) (ι y)) =
    L (B.symm (B (a + J (b - H₀))))
is not definitionally equal to target
  (mfderiv% ι (S.tube (z + (0, 0), 0))) (((mfderiv% fun q => S.tube (q, 0)) (z + (0, 0))) (1, 0)) +
      (roundSpatialAmbientStructure D P.complexStructure (z.2, ι (S.tube (z, 0))))
        ((mfderiv% ι (S.tube (z + (0, 0), 0))) (((mfderiv% fun q => S.tube (q, 0)) (z + (0, 0))) (0, 1)) -
          (spatialAmbientHeightField D axes) (ι (S.tube (z, 0)))) =
    (mfderiv% ι (S.tube (z + (0, 0), 0)))
      ((S.tube_frame (z + (0, 0)) 0 h0).symm
        ((S.tube_frame z 0 h0)
          (((mfderiv% fun w => S.tube (w, 0)) z) (1, 0) +
            (P.complexStructure.tangentEndomorphism (z.2, S.tube (z, 0)))
              (((mfderiv% fun w => S.tube (w, 0)) z) (0, 1) -
                σ.hamiltonianVectorField (fun y => P.hamiltonian (z.2, y)) (S.tube (z, 0))))))
```

## Line205: actual unused section instance warning

Original full-job lines915–920; selected UTF-8 bytes506; SHA256 `2e1f4c4f816059b7489247bcd6053dc9ae8bfe20d3f264ff1aff9a5ffd62fffe`.

```text
warning: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:205:0: automatically included section variable(s) unused in theorem `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueAmbientResidual_eq_native`:
  [DecidableEq E]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq E] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

## Line294: actual derivative application mismatch

Original full-job lines921–933; selected UTF-8 bytes658; SHA256 `362666dc304386266dea0406b76529ed8de6091878850f0cbad12a3d7f0b1605`.

```text
error: JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReaderCorrectionBound.lean:294:4: Type mismatch: After simplification, term
  fderiv_tube_section_apply hτ₀ (differentiableAt_const 0) v
 has type
  (fderiv ℝ (fun w' => W.tube.ambientShift ι 0 (w', 0)) z) v =
    (horizontal (W.tube.ambientShift ι 0) z 0) v +
      (vertical (W.tube.ambientShift ι 0) z 0) ((fderiv ℝ (fun x => 0) z) v)
but is expected to have type
  (fderiv ℝ (fun q => τ₀ (q, 0)) z) v = (horizontal τ₀ z 0) v

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 21
  Real.instZero ↦ 4
  fderiv ↦ 48
```

The original warning remains subject to the existing warning-as-error policy. The diagnostic's linter-disable suggestion is quoted original output, not a proposed workflow or proof-option change. No repair is authored by this evidence record.
