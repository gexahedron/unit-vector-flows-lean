module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseAlign
import all JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Patch

/-! The existential exterior comparison API does not expose its
selected maps. Reuse its exact constructor and geometric estimates,
retaining both constant physical alignment equalities in the result.
In particular the proof never appeals to an arbitrary witness of the
old Nonempty statement when evaluating the physical phase tests. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames
open Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Comparison

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩



theorem exists_leftPatchComparison_with_align {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    ∃ C : PatchComparison W Mo.left.planes Mo.leftSymbol 0,
      ∀ R (hR : W.frames.start ≤ R) z,
        C.toWhole R z = (((shiftedOn_left W Mo R hR).align (-1)).symm).toContinuousLinearMap ∧
        C.fromWhole R z = ((shiftedOn_left W Mo R hR).align (-1)).toContinuousLinearMap := by
  have hs₀ : (-1 : ℝ) ∈ Iic (-1) := le_rfl
  have hδ : 0 ≤ δ := hw.1.le
  have hsub : Iio (-1 : ℝ) ⊆ Iic (-1) := Iio_subset_Iic_self
  refine ⟨patchComparisonOfAlign W Mo.left.planes Mo.leftSymbol 0
    (fun R hR ↦ (shiftedOn_left W Mo R hR).align (-1))
    (fun R hR x ↦ (shiftedOn_left W Mo R hR).norm_apply hs₀ x) ?_ ?_, ?_⟩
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
  · intro R hR z
    constructor <;> simp only [patchComparisonOfAlign,dite_eq_left hR]


theorem exists_rightPatchComparison_with_align {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W) :
    ∃ C : PatchComparison W Mo.right.planes Mo.rightSymbol 2,
      ∀ R (hR : W.frames.start ≤ R) z,
        C.toWhole R z = (((shiftedOn_right W Mo R hR).align 1).symm).toContinuousLinearMap ∧
        C.fromWhole R z = ((shiftedOn_right W Mo R hR).align 1).toContinuousLinearMap := by
  have hs₀ : (1 : ℝ) ∈ Ici 1 := le_rfl
  have hδ : 0 ≤ δ := hw.1.le
  have hsub : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
  refine ⟨patchComparisonOfAlign W Mo.right.planes Mo.rightSymbol 2
    (fun R hR ↦ (shiftedOn_right W Mo R hR).align 1)
    (fun R hR x ↦ (shiftedOn_right W Mo R hR).norm_apply hs₀ x) ?_ ?_, ?_⟩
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
  · intro R hR z
    constructor <;> simp only [patchComparisonOfAlign,dite_eq_left hR]


end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_leftPatchComparison_with_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_leftPatchComparison_with_align


/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_rightPatchComparison_with_align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_rightPatchComparison_with_align
