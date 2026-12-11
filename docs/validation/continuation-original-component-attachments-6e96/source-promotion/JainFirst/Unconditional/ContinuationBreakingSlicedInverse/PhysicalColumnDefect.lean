module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnOperator
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Native.BlockF2WeightGauge

/-!
# Equation defect of the original completed physical column

UNCOMPILED RESEARCH CANDIDATE.

An actual original weighted kernel vector first passes through the exact
directional multiplier, then the genuine unweighted translation and fibre
patch, and finally the original smooth weight gauge. The completed forward
commutator controls its equation defect. The estimate retains the original
source/target norms and both gauge factors. It does not identify a weighted
translation with an isometry or presume a kernel vector of the glued operator.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Coeff" => Lp ((E × E × E) →L[ℝ] E) ∞ ν

/-- The original weighted component kernel and the actual completed
forward commutator give the quantitative defect of the literal physical
column. The derivative, original weight and the actual patch are unchanged.
The commutator premise is supplied by the separate native cutoff theorem. -/
theorem norm_original_physicalPatchedColumnMap_defect_le
    (M N : Coeff)
    (hM : ∀ᵐ z ∂ν, ∀ w : E, M z (0, w, 0) = w)
    (hN : ∀ᵐ z ∂ν, ∀ w : E, N z (0, w, 0) = w)
    (v : StripW1p δ P 4) (hKernel : stripJetOperator δ P 4 N v = 0)
    (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q)
    {η : ℝ} (hη : 0 ≤ η)
    (hCommutator :
      ‖(stripJetOperator 0 Q 4 (stripSmoothWeightSpliceSymbol M δ)).comp
            (nativeFibrePatch 4 a b) -
          (nativeFibreMerge 4 a b).comp
            (stripJetOperator 0 P 4 (stripDirectionalSymbol N α))‖ ≤ η) :
    ‖(stripJetOperator δ Q 4 M).comp (physicalPatchedColumnMap v a α hα b)‖ ≤
      Real.exp |δ| * (η * ((1 + |α|) * ‖v‖)) := by
  let Y := StripLp (E := E) 4
  let d := physicalDirectionalSource v α hα
  let T := stripWeightTargetGauge (V := E) δ 4
  let Tb := stripWeightTargetGauge (V := E) (-δ) 4
  let G := stripWeightGauge δ 0 Q 4
  let G₀ := stripWeightGauge 0 δ Q 4
  let U : StripW1p 0 P 4 →L[ℝ] StripW1p 0 Q 4 := nativeFibrePatch 4 a b
  let V : Y →L[ℝ] Y := nativeFibreMerge 4 a b
  let D₀ : StripW1p 0 Q 4 →L[ℝ] Y :=
    stripJetOperator 0 Q 4 (stripSmoothWeightSpliceSymbol M δ)
  let Dδ : StripW1p δ Q 4 →L[ℝ] Y := stripJetOperator δ Q 4 M
  let A : StripW1p 0 P 4 →L[ℝ] Y :=
    stripJetOperator 0 P 4 (stripDirectionalSymbol N α)
  let H : StripW1p 0 P 4 →L[ℝ] Y := D₀.comp U - V.comp A
  have ha : |α| ≤ δ - 0 := by simpa only [sub_zero] using hα
  have hDirectional := DFunLike.congr_fun
    (stripJetOperator_directional δ 0 α ha P 4 N hN) v
  have hd : A d = 0 := by
    change A d = stripDirectionalTarget δ 0 α ha 4
      (stripJetOperator δ P 4 N v) at hDirectional
    simpa only [hKernel, map_zero] using hDirectional
  have hdNorm : ‖d‖ ≤ (1 + |α|) * ‖v‖ :=
    ((stripDirectionalSource δ 0 α ha P 4).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (norm_stripDirectionalSource_le δ 0 α ha P 4) (norm_nonneg v))
  have hGauge : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ :=
    stripJetOperator_smoothWeightSplice_gauge Q 4 M δ hM
  have hPoint : D₀ (G (G₀ (U d))) = T (Dδ (G₀ (U d))) :=
    DFunLike.congr_fun hGauge (G₀ (U d))
  have hGG : G (G₀ (U d)) = U d := G.apply_symm_apply (U d)
  have hTT : Tb (T (Dδ (G₀ (U d)))) = Dδ (G₀ (U d)) := T.symm_apply_apply _
  have hTransfer : Dδ (G₀ (U d)) = Tb (D₀ (U d)) :=
    hTT.symm.trans ((congrArg (fun y : Y ↦ Tb y) hPoint.symm).trans
      (congrArg (fun w : StripW1p 0 Q 4 ↦ Tb (D₀ w)) hGG))
  have hH : ‖H‖ ≤ η := hCommutator
  have hEval : H d = D₀ (U d) := by
    change D₀ (U d) - V (A d) = D₀ (U d)
    simp only [hd, map_zero, sub_zero]
  have hSmall : ‖D₀ (U d)‖ ≤ η * ((1 + |α|) * ‖v‖) := by
    calc
      _ = ‖H d‖ := congrArg (fun y : Y ↦ ‖y‖) hEval.symm
      _ ≤ ‖H‖ * ‖d‖ := H.le_opNorm d
      _ ≤ η * ‖d‖ := mul_le_mul_of_nonneg_right hH (norm_nonneg d)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdNorm hη
  have hTarget : ‖Tb.toContinuousLinearMap‖ ≤ Real.exp |δ| := by
    simpa only [Tb, abs_neg] using norm_stripWeightTargetGauge_le (E := E) (-δ) 4
  rw [norm_comp_physicalPatchedColumnMap]
  change ‖Dδ (G₀ (U d))‖ ≤ _
  calc
    _ = ‖Tb (D₀ (U d))‖ := congrArg (fun y : Y ↦ ‖y‖) hTransfer
    _ ≤ ‖Tb.toContinuousLinearMap‖ * ‖D₀ (U d)‖ :=
      Tb.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul hTarget hSmall (norm_nonneg _) (Real.exp_nonneg _)

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
