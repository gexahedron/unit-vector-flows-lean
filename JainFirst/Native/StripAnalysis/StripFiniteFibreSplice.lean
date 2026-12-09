module

public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator

/-! The actual strip inverse can be spliced with a separate stationary
neck and both shifted component operators. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "Y" => StripLp (E := E) p
local notation "W[" P "]" => StripW1p 0 P p

/-- A finite sum of genuine translated native inverses is a right inverse
after the quantitative Neumann correction. This includes a stationary
neck model with shift zero. -/
theorem exists_nativeFiniteFibreSplice_rightInverse {ι : Type} [Fintype ι] (P : ι → Planes)
    (Q : Planes) (a : ι → ℝ)
    (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a i)) Q)
    (C : ∀ i, StripFibreMap Q (shiftedStripPlanes (P i) (a i)))
    (A : Symbol) (A₀ : ι → Symbol) (I : ∀ i, Y →L[ℝ] W[P i])
    (hI : ∀ i, (stripJetOperator 0 (P i) p (A₀ i)).comp (I i) = ContinuousLinearMap.id ℝ Y)
    (hPartition : ∀ᵐ z ∂ν, ∀ v : E, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hLocal : ∀ i, ∀ᵐ z ∂ν,
      ‖(A z).comp (stripFibreJetField (B i).toFun z) -
        ((B i).toFun z).comp (A₀ i (z+(a i,0)))‖ ≤ ε i)
    (hSmall : (∑ i, ε i * (‖I i‖ * ‖(C i).targetMap p‖)) ≤ 1/2) :
    ∃ Qinv : Y →L[ℝ] W[Q], (stripJetOperator 0 Q p A).comp Qinv = ContinuousLinearMap.id ℝ Y ∧
      ‖Qinv‖ ≤ 2 * ∑ i, ‖(B i).sourceMap 0 p‖ * (‖I i‖ * ‖(C i).targetMap p‖) := by
  classical
  let D := stripJetOperator 0 Q p A
  let D₀ (i : ι) := stripJetOperator 0 (P i) p (A₀ i)
  let B' (i : ι) := nativeFibrePatch p (a i) (B i)
  let C' (i : ι) := nativeFibreCut p (a i) (C i)
  let M (i : ι) := nativeFibreMerge p (a i) (B i)
  let K (i : ι) := (I i).comp (C' i)
  let Q₀ := ∑ i, (B' i).comp (K i)
  let Error (i : ι) := D.comp (B' i) - (M i).comp (D₀ i)
  have hP : (∑ i, (M i).comp (C' i)) = ContinuousLinearMap.id ℝ Y := by
    unfold M C'
    simp only [nativeFibreMerge_comp_cut]
    exact stripFibrePartition_target C B p hPartition
  have hComp (i : ι) : ((M i).comp (D₀ i)).comp (K i) = (M i).comp (C' i) := by
    unfold K
    rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (D₀ i),
      show (D₀ i).comp (I i) = ContinuousLinearMap.id ℝ _ from hI i, ContinuousLinearMap.id_comp]
  have hEq : D.comp Q₀ - ContinuousLinearMap.id ℝ Y = ∑ i, (Error i).comp (K i) := by
    have hs : D.comp Q₀ = ∑ i, D.comp ((B' i).comp (K i)) := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [Q₀,ContinuousLinearMap.comp_apply,sum_apply,map_sum]
    rw [hs,← hP,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change _ = (D.comp (B' i) - (M i).comp (D₀ i)).comp (K i)
    rw [ContinuousLinearMap.sub_comp,hComp,ContinuousLinearMap.comp_assoc]
  have hK (i : ι) : ‖K i‖ ≤ ‖I i‖ * ‖(C i).targetMap p‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_nativeFibreCut_le p (a i) (C i)) (norm_nonneg _))
  have hError (i : ι) : ‖Error i‖ ≤ ε i :=
    norm_nativeFibre_spliceCommutator_le p (a i) (B i) A (A₀ i) (hε i) (hLocal i)
  have hDef : ‖D.comp Q₀-ContinuousLinearMap.id ℝ Y‖ ≤ 1/2 := by
    rw [hEq]
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (fun i _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)).trans hSmall
    exact mul_le_mul (hError i) (hK i) (norm_nonneg (K i)) (hε i)
  obtain ⟨Qinv,hQ,hN⟩ := StripGluing.exists_rightInverse_of_approx_half D Q₀ hDef
  refine ⟨Qinv,hQ,hN.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (norm_nativeFibrePatch_le p (a i) (B i)) (hK i)
    (norm_nonneg (K i)) (norm_nonneg ((B i).sourceMap 0 p))

end JainFirst.Native.StripAnalysis
