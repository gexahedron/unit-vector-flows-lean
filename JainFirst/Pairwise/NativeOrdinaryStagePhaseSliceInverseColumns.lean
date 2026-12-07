module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseNativeFit
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseSpliceAnalytic
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInversePhaseBound
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumnAlgebra

/-! The two literal patched ordinary translation columns, their original
weighted derivative defects, and the two physical phase responses. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis JainFirst.Native.Slice.Block
open TrineAmbient.PhysicalPhaseSlices NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.Frames.NeckContinuity (NeckRay)
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Comparison

open JainFirst.StripGluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v) (C : OriginalPairPhysicalPhaseSlices W)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)
local notation "Z" R:max => restoredPlanes (B R)
local notation "S₀" R:max => stripSmoothWeightSpliceSymbol (spliceCoefficient (B R)) δ

/-- Uniform paired-phase bound on the same coefficient completion.
The projection transport is isometric, and the bound is independent
of both the neck's original twist and the compact support location. -/
theorem exists_uniform_scaledOrdinaryPhaseOnRestored_bound :
    ∃ B₀ > (0 : ℝ), ∀ (R : NeckRay W), 0 ≤ R.val →
      ‖scaledOrdinaryPhaseOnRestored W C R‖ ≤ B₀ := by
  obtain ⟨B₀,hB₀,hB⟩ := exists_uniform_member_scaled_phase_bounds W C
  refine ⟨B₀,hB₀,fun R hR ↦ ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hB₀.le
  intro x
  let e := literalCoefficientState W R
  let y := e.symm x
  have he : e y = x := e.apply_symm_apply x
  have hNorm : ‖y‖ = ‖x‖ := (literalCoefficientState_norm W R y).symm.trans (congrArg norm he)
  have hc := DFunLike.congr_fun (scaledOrdinaryPhase_comp_literalCoefficientState W C R) y
  change scaledOrdinaryPhaseOnRestored W C R (e y) = (Real.exp (δ * R.val) • C.phaseMap R) y at hc
  calc
    ‖scaledOrdinaryPhaseOnRestored W C R x‖ = ‖(Real.exp (δ * R.val) • C.phaseMap R) y‖ := by
      rw [← hc, he]
    _ ≤ B₀ * ‖y‖ := by
      change max ‖(Real.exp (δ * R.val) • C.left_functional R) y‖
        ‖(Real.exp (δ * R.val) • C.right_functional R) y‖ ≤ B₀ * ‖y‖
      exact max_le
        (((Real.exp (δ * R.val) • C.left_functional R).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hB R hR).1 (norm_nonneg _)))
        (((Real.exp (δ * R.val) • C.right_functional R).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (hB R hR).2 (norm_nonneg _)))
    _ = B₀ * ‖x‖ := congrArg (B₀ * ·) hNorm

/-- The actual two columns obey the weighted derivative norm and phase
response estimates using one pair of exact retained exterior cut maps. -/
theorem exists_ordinaryPhysicalColumns
    (Mo : ExteriorModels W) (R : NeckRay W) (hR : 0 < R.val) (hWin : 2 * C.width ≤ R.val)
    (bL : StripFibreMap (shiftedStripPlanes Mo.left.planes R.val) (Z R))
    (bR : StripFibreMap (shiftedStripPlanes Mo.right.planes (-R.val)) (Z R))
    (hbL : ∀ z, bL.toFun z = threeStripSourceWeight R.val 0 z.1 •
      ((shiftedOn_left W Mo R.val R.property).align (-1)).symm.toContinuousLinearMap)
    (hbR : ∀ z, bR.toFun z = threeStripSourceWeight R.val 2 z.1 •
      ((shiftedOn_right W Mo R.val R.property).align 1).symm.toContinuousLinearMap)
    (qL : StripW1p 0 Mo.left.planes 4) (qR : StripW1p 0 Mo.right.planes 4)
    (hL : (fun z : Point ↦ (qL.val z).1) =ᵐ[ν] fun z ↦ Real.exp (-δ * z.1) •
      mixedStageCompatibleCoreTranslationField G φ W.axes u Mo.left.frame z)
    (hR' : (fun z : Point ↦ (qR.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ * z.1) •
      mixedStageCompatibleCoreTranslationField G φ W.axes v Mo.right.frame z)
    (hL0 : stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol qL = 0)
    (hR0 : stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol qR = 0)
    {K η : ℝ} (_hK : 0 ≤ K) (hη : 0 ≤ η)
    (hBL : ‖bL.sourceMap 0 4‖ ≤ K) (hBR : ‖bR.sourceMap 0 4‖ ≤ K)
    (hDL : ∀ᵐ z ∂ν, ‖((S₀ R) z).comp (stripFibreJetField bL.toFun z) -
      (bL.toFun z).comp (Mo.leftSymbol (z + (R.val,0)))‖ ≤ η)
    (hDR : ∀ᵐ z ∂ν, ‖((S₀ R) z).comp (stripFibreJetField bR.toFun z) -
      (bR.toFun z).comp (Mo.rightSymbol (z + (-R.val,0)))‖ ≤ η) :
    let m := ordinaryPhaseMass C.left (leftPhysicalTranslation W) +
      ordinaryPhaseMass C.right (rightPhysicalTranslation W)
    let o := ‖qL‖ + ‖qR‖
    ∃ U : Point →L[ℝ] StripW1p δ (Z R) 4,
      ‖U‖ ≤ (Real.exp |δ| * (1 + |δ|)) * K * o ∧
      ‖(spliceDerivative (B R)).comp U‖ ≤ Real.exp |δ| * η * o ∧
      ‖(scaledOrdinaryPhaseOnRestored W C R).comp U - ContinuousLinearMap.id ℝ Point‖ ≤
        (δ / R.val) * m := by
  let G₀ := stripWeightGauge 0 δ (Z R) 4
  let X₀ := G₀ (nativeFibrePatch 4 R.val bL qL)
  let X₁ := G₀ (nativeFibrePatch 4 (-R.val) bR qR)
  let U := physicalTwoColumns X₀ X₁
  refine ⟨U,?_,?_,?_⟩
  · have hG : ‖G₀.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) := by
      simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ (Z R) 4
    have hX₀ : ‖X₀‖ ≤ (Real.exp |δ| * (1 + |δ|)) * (K * ‖qL‖) := by
      have h := (norm_nativeFibrePatch_le 4 R.val bL).trans hBL
      exact (G₀.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hG (((nativeFibrePatch 4 R.val bL).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _) (by positivity))
    have hX₁ : ‖X₁‖ ≤ (Real.exp |δ| * (1 + |δ|)) * (K * ‖qR‖) := by
      have h := (norm_nativeFibrePatch_le 4 (-R.val) bR).trans hBR
      exact (G₀.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hG (((nativeFibrePatch 4 (-R.val) bR).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _) (by positivity))
    exact (norm_physicalTwoColumns_le X₀ X₁).trans
      ((add_le_add hX₀ hX₁).trans_eq (by ring))
  · have h₀ := norm_ordinary_patchedMode_residual W R.property Mo.leftSymbol R.val bL qL hL0 hη hDL
    have h₁ := norm_ordinary_patchedMode_residual W R.property Mo.rightSymbol (-R.val) bR qR hR0 hη hDR
    exact (norm_comp_physicalTwoColumns_le _ X₀ X₁).trans
      ((add_le_add h₀ h₁).trans_eq (by ring))
  · have h₀ := left_physical_patched_response W Mo C R hR hWin bL hbL qL hL
    have h₁ := right_physical_patched_response W Mo C R hR hWin bR hbR qR hR'
    let mL := ordinaryPhaseMass C.left (leftPhysicalTranslation W)
    let mR := ordinaryPhaseMass C.right (rightPhysicalTranslation W)
    have hmL : 0 ≤ mL := ordinaryPhaseMass_nonneg _ _
    have hmR : 0 ≤ mR := ordinaryPhaseMass_nonneg _ _
    have hδR : 0 ≤ δ / R.val := div_nonneg hw.1.le hR.le
    let A₀ : StripW1p δ (Z R) 4 →L[ℝ] ℝ := Real.exp (δ * R.val) •
      C.left.sourceFunctional (planes := Z R) hw.1.le R.val (phaseInverseTwist W R)
    let A₁ : StripW1p δ (Z R) 4 →L[ℝ] ℝ := Real.exp (δ * R.val) •
      C.right.sourceFunctional (planes := Z R) hw.1.le (-R.val) (phaseInverseTwist W R)
    change ‖(A₀.prod A₁).comp U - ContinuousLinearMap.id ℝ Point‖ ≤ (δ / R.val) * (mL+mR)
    apply norm_physicalTwoColumns_phase_error_le _ _ _ _ (mul_nonneg hδR (add_nonneg hmL hmR))
    · exact h₀.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmR) hδR)
    · exact h₁.1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmL) hδR)
    · exact h₀.2
    · exact h₁.2

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_ordinaryPhysicalColumns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_ordinaryPhysicalColumns
