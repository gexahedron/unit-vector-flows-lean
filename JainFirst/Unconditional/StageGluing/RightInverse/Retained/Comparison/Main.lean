module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Patch
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Instance
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Window
public import JainFirst.Floer.CompactLengthShiftCore

/-!
# Package B: the exterior comparison of the retained framed family

`exteriorComparison : ExteriorComparison G φ` (frozen in `Retained/Interfaces.lean`): for every
member with its weight, every stage, every broken pair `(u, v)` and every pair of exterior models
`Mo` of the retained family `W = retainedFrames G φ hw u v`, the left model is comparable with the
retained restored preglues on the patch `s < -R/16` (shift `+R`) and the right model on `s > R/16`
(shift `-R`).

* `shiftedOn_left` / `shiftedOn_right`: on `s ≤ -1` (resp. `s ≥ 1`) the retained restored preglue at
  neck `R` is the shifted model: its straightened core is the translate of `u` (resp. `v`) by
  `preglue_column_left/right`, and its transport is the translated model frame (`W.left`, `W.right`
  by `Mo.left_frame`, `Mo.right_frame`) times `leftAlign R` (resp. `rightAlign R`), by
  `restored_transport` and `left_eq`/`right_eq`. The axes of the restored preglue equal the model
  axes by `restored_framed` (`UniformlyFramed`).
* The comparison maps are the constant inverse alignments (`patchComparisonOfAlign`); the planes
  correspond exactly and the coefficients are exactly conjugate (`exterior_facts`); the defect is
  the weight term `δ / s² ≤ δ (16 / R)²` only (`exteriorDefect_ae`).

No regularity, no `s ≠ ∅` and no smallness of the spliced transport on the window are used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Frames.Transport (preglue_column_left preglue_column_right
  stripParameter_val_le stripMap_param)
open JainFirst.Native.BlockG2 (lengthShift_stripParameter)
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace Comparison

/-- The weight term is eventually small on the exterior patches. -/
theorem weight_le {δ ε R x : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hR : 16 * (δ / ε + 1) ≤ R)
    (hx : R / 16 ≤ |x|) : δ / |x| ^ 2 ≤ ε := by
  have hq : 0 ≤ δ / ε := div_nonneg hδ hε.le
  have h₁ : δ / ε + 1 ≤ |x| := by linarith
  have hx₁ : 1 ≤ |x| := by linarith
  have hpos : 0 < |x| := by linarith
  have hsq : |x| ≤ |x| ^ 2 := by nlinarith
  have hdε : δ ≤ ε * |x| := by
    have h := (div_le_iff₀ hε).1 (show δ / ε ≤ |x| by linarith)
    linarith [mul_comm (|x|) ε]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Left exterior shift.** On `s ≤ -1` the retained restored preglue at neck `R` is the left
model shifted by `R`, with constant alignment `leftAlign R`. -/
theorem shiftedOn_left {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) (R : ℝ) (hR : W.frames.start ≤ R) :
    ShiftedOn (W.restored R hR).transport Mo.left.frame (Iic (-1)) R (W.frames.leftAlign R) where
  map_eq s' hs' t := by
    have hax := (W.restored_framed R hR).1
    have hq : ((stripParameter s', t).1 : ℝ) ≤ stripParameter (-1) := stripParameter_val_le.2 hs'
    rw [hax, preglue_column_left G W.axes ((W.restored R hR).construction.physical G φ P) hq]
    simp only [lengthShift_stripParameter]
  matrix_eq s' hs' t d := by
    rw [W.restored_transport R hR d, Mo.left_frame]
    have h := W.frames.left_eq R hR d (s', (t : ℝ)) t.property hs'
    dsimp only at h
    rw [stripMap_param, stripMap_param] at h
    exact h

/-- **Right exterior shift.** On `s ≥ 1` the retained restored preglue at neck `R` is the right
model shifted by `-R`, with constant alignment `rightAlign R`. -/
theorem shiftedOn_right {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) (R : ℝ) (hR : W.frames.start ≤ R) :
    ShiftedOn (W.restored R hR).transport Mo.right.frame (Ici 1) (-R) (W.frames.rightAlign R) where
  map_eq s' hs' t := by
    have hax := (W.restored_framed R hR).1
    have hq : (stripParameter 1 : ℝ) ≤ (stripParameter s', t).1 := stripParameter_val_le.2 hs'
    rw [hax, preglue_column_right G W.axes ((W.restored R hR).construction.physical G φ P) hq]
    simp only [lengthShift_stripParameter]
  matrix_eq s' hs' t d := by
    rw [W.restored_transport R hR d, Mo.right_frame]
    have h := W.frames.right_eq R hR d (s', (t : ℝ)) t.property hs'
    dsimp only at h
    rw [stripMap_param, sub_eq_add_neg, stripMap_param] at h
    exact h

/-- **The left exterior patch comparison.** -/
theorem nonempty_leftPatchComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Nonempty (PatchComparison W Mo.left.planes Mo.leftSymbol 0) := by
  have hs₀ : (-1 : ℝ) ∈ Iic (-1) := le_rfl
  have hδ : 0 ≤ δ := hw.1.le
  have hsub : Iio (-1 : ℝ) ⊆ Iic (-1) := Iio_subset_Iic_self
  refine ⟨patchComparisonOfAlign W Mo.left.planes Mo.leftSymbol 0
    (fun R hR ↦ (shiftedOn_left W Mo R hR).align (-1))
    (fun R hR x ↦ (shiftedOn_left W Mo R hR).norm_apply hs₀ x) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (16 : ℝ)] with R hR16 hR side s' hs' x
    have hlt : s' < -R / 16 := hs'
    have hs1 : s' ∈ Iic (-1) := by
      change s' ≤ -1
      linarith
    exact (exterior_facts (W.restored_framed R hR).1 W.hamiltonian_eq
      (W.restored R hR).coefficientSection Mo.left (shiftedOn_left W Mo R hR) hs₀ isOpen_Iio
      hsub).1 s' hs1 side x
  · intro ε hε
    filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (16 * (δ / ε + 1))]
      with R hR16 hRε hR
    have hS := shiftedOn_left W Mo R hR
    have hF := (exterior_facts (W.restored_framed R hR).1 W.hamiltonian_eq
      (W.restored R hR).coefficientSection Mo.left hS hs₀ isOpen_Iio hsub).2
    have hFrames : ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R 0 →
        ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
            (Dart E → EuclideanSpace ℝ (Fin 2)),
          spliceCoefficient (W.restored R hR) z
              ((hS.align (-1)).symm j.1, (hS.align (-1)).symm j.2.1, (hS.align (-1)).symm j.2.2) =
            (hS.align (-1)).symm (sectionCoefficient Mo.left (z + (R, 0)) j) := by
      filter_upwards [hF] with z hz hzP
      have hlt : z.1 < -R / 16 := hzP
      exact hz (show z.1 < -1 by linarith)
    have hsign : ∀ z ∈ spatialSpliceFramePatch R 0,
        z.1 ≠ 0 ∧ (if 0 ≤ z.1 then δ else -δ) = -δ := by
      intro z hz
      have hlt : z.1 < -R / 16 := hz
      have hneg : z.1 < 0 := by linarith
      exact ⟨hneg.ne, by rw [ite_eq_right (not_le_of_gt hneg)]⟩
    have hD := exteriorDefect_ae (spliceCoefficient (W.restored R hR))
      (sectionCoefficient Mo.left) ((hS.align (-1)).symm :
        (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
      (hS.norm_symm_le_one hs₀) hδ R (-δ) (spatialSpliceFramePatch R 0) hsign hFrames
    filter_upwards [hD] with z hz hzP
    have hlt : z.1 < -R / 16 := hzP
    have hx : R / 16 ≤ |z.1| := by
      rw [abs_of_neg (by linarith : z.1 < 0)]
      linarith
    exact (hz hzP).trans (weight_le hδ hε hRε hx)

/-- **The right exterior patch comparison.** -/
theorem nonempty_rightPatchComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    Nonempty (PatchComparison W Mo.right.planes Mo.rightSymbol 2) := by
  have hs₀ : (1 : ℝ) ∈ Ici 1 := le_rfl
  have hδ : 0 ≤ δ := hw.1.le
  have hsub : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
  refine ⟨patchComparisonOfAlign W Mo.right.planes Mo.rightSymbol 2
    (fun R hR ↦ (shiftedOn_right W Mo R hR).align 1)
    (fun R hR x ↦ (shiftedOn_right W Mo R hR).norm_apply hs₀ x) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (16 : ℝ)] with R hR16 hR side s' hs' x
    have hlt : R / 16 < s' := hs'
    have hs1 : s' ∈ Ici 1 := by
      change 1 ≤ s'
      linarith
    exact (exterior_facts (W.restored_framed R hR).1 W.hamiltonian_eq
      (W.restored R hR).coefficientSection Mo.right (shiftedOn_right W Mo R hR) hs₀ isOpen_Ioi
      hsub).1 s' hs1 side x
  · intro ε hε
    filter_upwards [eventually_ge_atTop (16 : ℝ), eventually_ge_atTop (16 * (δ / ε + 1))]
      with R hR16 hRε hR
    have hS := shiftedOn_right W Mo R hR
    have hF := (exterior_facts (W.restored_framed R hR).1 W.hamiltonian_eq
      (W.restored R hR).coefficientSection Mo.right hS hs₀ isOpen_Ioi hsub).2
    have hFrames : ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R 2 →
        ∀ j : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
            (Dart E → EuclideanSpace ℝ (Fin 2)),
          spliceCoefficient (W.restored R hR) z
              ((hS.align 1).symm j.1, (hS.align 1).symm j.2.1, (hS.align 1).symm j.2.2) =
            (hS.align 1).symm (sectionCoefficient Mo.right (z + (-R, 0)) j) := by
      filter_upwards [hF] with z hz hzP
      have hlt : R / 16 < z.1 := hzP
      exact hz (show 1 < z.1 by linarith)
    have hsign : ∀ z ∈ spatialSpliceFramePatch R 2,
        z.1 ≠ 0 ∧ (if 0 ≤ z.1 then δ else -δ) = δ := by
      intro z hz
      have hlt : R / 16 < z.1 := hz
      have hpos : 0 < z.1 := by linarith
      exact ⟨hpos.ne', by rw [ite_eq_left hpos.le]⟩
    have hD := exteriorDefect_ae (spliceCoefficient (W.restored R hR))
      (sectionCoefficient Mo.right) ((hS.align 1).symm :
        (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
      (hS.norm_symm_le_one hs₀) hδ (-R) δ (spatialSpliceFramePatch R 2) hsign hFrames
    filter_upwards [hD] with z hz hzP
    have hlt : R / 16 < z.1 := hzP
    have hx : R / 16 ≤ |z.1| := by
      rw [abs_of_pos (by linarith : 0 < z.1)]
      exact hlt.le
    exact (hz hzP).trans (weight_le hδ hε hRε hx)

end Comparison

/-- **Package B (`ExteriorComparison`).** For every member with its weight, every stage, every
broken pair and every pair of exterior models of the retained family, the left model is comparable
on the patch `s < -R/16` and the right model on the patch `s > R/16`. -/
theorem exteriorComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorComparison G φ := by
  intro a εL F aL P δ hw s input middle output u v Mo
  exact ⟨Comparison.nonempty_leftPatchComparison (retainedFrames G φ hw u v) Mo,
    Comparison.nonempty_rightPatchComparison (retainedFrames G φ hw u v) Mo⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
