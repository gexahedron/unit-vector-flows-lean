module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhaseBound

/-! Uniform bounds for both actual scaled ordinary-stage phase covectors,
with the moving original corner twists and exactly the original weight.
The scaling is only for the quantitative estimate; their common kernel
is the unchanged original slice. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames NativeOrdinaryTwistedSpliceSource
open Unconditional.StageGluing.Frames.NeckContinuity (NeckRay)
open NativeOrdinaryPhysicalPhaseSlices TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

section Member

variable {s : Finset E} {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)

private theorem norm_literalSourceTwist_symm_apply_le (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) :
    ‖(literalSourceTwist W R).symm x‖ ≤ ‖x‖ := by
  have h := norm_literalSourceTwist W R ((literalSourceTwist W R).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.ge

/-- The factor exp(δR) restores a uniform upper bound for the actual
same moving ordinary phase covectors. No fixed-bound assumption on
a new coordinate gauge is used. -/
theorem exists_uniform_member_scaled_phase_bounds (C : OriginalPairPhysicalPhaseSlices W) :
    ∃ B > (0 : ℝ), ∀ R : NeckRay W, 0 ≤ R.val →
      ‖Real.exp (δ * R.val) • C.left_functional R‖ ≤ B ∧
        ‖Real.exp (δ * R.val) • C.right_functional R‖ ≤ B := by
  obtain ⟨L,hL,hBoundL⟩ := C.left.exists_uniform_neckScaled_source_bound δ hw.1.le
    (ContinuousLinearEquiv.refl ℝ Fibre)
  obtain ⟨M,hM,hBoundR⟩ := C.right.exists_uniform_neckScaled_source_bound δ hw.1.le
    (ContinuousLinearEquiv.refl ℝ Fibre)
  refine ⟨max L M,hL.trans_le (le_max_left _ _),fun R hR ↦ ?_⟩
  let T := literalSourceTwist W R
  have hLread :
      (C.left_functional R).comp T.toContinuousLinearMap =
        C.left.sourceFunctional hw.1.le R.val (ContinuousLinearEquiv.refl ℝ Fibre) := by
    change (C.left_functional R).comp (literalSourceTwist W R).toContinuousLinearMap = _
    rw [OriginalPairPhysicalPhaseSlices.left_functional,literalSourceTwist,
      literalPhaseFunctional_comp_twist]
  have hRread :
      (C.right_functional R).comp T.toContinuousLinearMap =
        C.right.sourceFunctional hw.1.le (-R.val) (ContinuousLinearEquiv.refl ℝ Fibre) := by
    change (C.right_functional R).comp (literalSourceTwist W R).toContinuousLinearMap = _
    rw [OriginalPairPhysicalPhaseSlices.right_functional,literalSourceTwist,
      literalPhaseFunctional_comp_twist]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (le_trans hL.le (le_max_left _ _))
    intro x
    let y := T.symm x
    have hEq : C.left_functional R x =
        C.left.sourceFunctional hw.1.le R.val (ContinuousLinearEquiv.refl ℝ Fibre) y :=
      (congrArg (C.left_functional R) (T.apply_symm_apply x)).symm.trans
        (DFunLike.congr_fun hLread y)
    rw [smul_apply,hEq]
    have hN := (Real.exp (δ * R.val) • C.left.sourceFunctional
      hw.1.le R.val (ContinuousLinearEquiv.refl ℝ Fibre)).le_opNorm y
    have hBound := hBoundL R.val (twistedPlanes W R)
    rw [abs_of_nonneg hR] at hBound
    exact hN.trans (mul_le_mul (hBound.trans (le_max_left _ _))
      (norm_literalSourceTwist_symm_apply_le W R x) (norm_nonneg _) (hL.le.trans (le_max_left _ _)))
  · apply ContinuousLinearMap.opNorm_le_bound _ (le_trans hM.le (le_max_right _ _))
    intro x
    let y := T.symm x
    have hEq : C.right_functional R x =
        C.right.sourceFunctional hw.1.le (-R.val) (ContinuousLinearEquiv.refl ℝ Fibre) y :=
      (congrArg (C.right_functional R) (T.apply_symm_apply x)).symm.trans
        (DFunLike.congr_fun hRread y)
    rw [smul_apply,hEq]
    have hN := (Real.exp (δ * R.val) • C.right.sourceFunctional
      hw.1.le (-R.val) (ContinuousLinearEquiv.refl ℝ Fibre)).le_opNorm y
    have hBound := hBoundR (-R.val) (twistedPlanes W R)
    rw [abs_neg,abs_of_nonneg hR] at hBound
    exact hN.trans (mul_le_mul (hBound.trans (le_max_right _ _))
      (norm_literalSourceTwist_symm_apply_le W R x) (norm_nonneg _) (hM.le.trans (le_max_right _ _)))

end Member

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_uniform_member_scaled_phase_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_uniform_member_scaled_phase_bounds
