module

public import JainFirst.Native.StripAnalysis.StripFibreCutOperator

/-! An exact source partition and the component phase identities give
a norm estimate for the whole operator on its actual joint slice. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "Y" => StripLp (E := V) p
local notation "W[" P "]" => StripW1p 0 P p

/-- The actual two-sided component inverses on their selected transverse
slices provide a uniform left estimate for the whole operator, on the
joint slice read through the same localized fibre fields. -/
theorem norm_le_of_jointStripSpliceSlice {ι : Type} [Fintype ι]
    (P : ι → Planes) (Q : Planes) (a : ι → ℝ)
    (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a i)) Q)
    (C : ∀ i, StripFibreMap Q (shiftedStripPlanes (P i) (a i)))
    (A : Symbol) (A₀ : ι → Symbol) (I : ∀ i, Y →L[ℝ] W[P i])
    (hPartition : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (ε : ι → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hLocal : ∀ i, ∀ᵐ z ∂ν,
      ‖(A₀ i (z+(a i,0))).comp (stripFibreJetField (C i).toFun z) -
        ((C i).toFun z).comp (A z)‖ ≤ ε i)
    (hSmall : (∑ i, ‖(B i).sourceMap 0 p‖ * ‖I i‖ * ε i) ≤ 1/2)
    (x : W[Q])
    (hSlice : ∀ i, I i (stripJetOperator 0 (P i) p (A₀ i)
        (nativeFibreSourceCut p (a i) (C i) x)) = nativeFibreSourceCut p (a i) (C i) x) :
    ‖x‖ ≤ (2*∑ i, ‖(B i).sourceMap 0 p‖ * (‖I i‖ * ‖(C i).targetMap p‖)) *
      ‖stripJetOperator 0 Q p A x‖ := by
  classical
  let D := stripJetOperator 0 Q p A
  let D₀ (i : ι) := stripJetOperator 0 (P i) p (A₀ i)
  let B' (i : ι) := nativeFibrePatch p (a i) (B i)
  let C' (i : ι) := nativeFibreSourceCut p (a i) (C i)
  let E' (i : ι) := nativeFibreCut p (a i) (C i)
  let H (i : ι) := (D₀ i).comp (C' i) - (E' i).comp D
  let M (i : ι) := ‖(B i).sourceMap 0 p‖
  let b (i : ι) := ‖(C i).targetMap p‖
  have hId : (∑ i, (B' i).comp (C' i)) = ContinuousLinearMap.id ℝ W[Q] := by
    simp only [B', C',nativeFibrePatch_comp_sourceCut]
    exact stripFibrePartition_source C B p 0 le_rfl hPartition
  have hEq : x = (∑ i, B' i (I i (E' i (D x)))) + (∑ i, B' i (I i (H i x))) := by
    calc
      x = (∑ i, (B' i).comp (C' i)) x := by rw [hId]; rfl
      _ = ∑ i, B' i (I i (D₀ i (C' i x))) := by
        simp only [sum_apply,ContinuousLinearMap.comp_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [hSlice i]
      _ = _ := by
        rw [←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [H,sub_apply,ContinuousLinearMap.comp_apply,map_sub]
        abel
  have hOne (i : ι) : ‖B' i (I i (E' i (D x)))‖ ≤ M i*(‖I i‖*b i)*‖D x‖ := by
    have hp := norm_nativeFibrePatch_le p (a i) (B i)
    have hq := norm_nativeFibreCut_le p (a i) (C i)
    have hx := ((B' i).le_opNorm (I i (E' i (D x)))).trans
      (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    refine hx.trans ?_
    apply (mul_le_mul_of_nonneg_left ((I i).le_opNorm (E' i (D x))) (norm_nonneg ((B i).sourceMap 0 p))).trans
    have he := ((E' i).le_opNorm (D x)).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  have hTwo (i : ι) : ‖B' i (I i (H i x))‖ ≤ M i*‖I i‖*ε i*‖x‖ := by
    have hp := norm_nativeFibrePatch_le p (a i) (B i)
    have hq := norm_nativeFibre_cutCommutator_le p (a i) (C i) A (A₀ i) (hε i) (hLocal i)
    have hx := ((B' i).le_opNorm (I i (H i x))).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    refine hx.trans ?_
    apply (mul_le_mul_of_nonneg_left ((I i).le_opNorm (H i x)) (norm_nonneg ((B i).sourceMap 0 p))).trans
    have he := ((H i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  let K := ∑ i, M i*(‖I i‖*b i)
  have hK : ‖x‖ ≤ K*‖D x‖ + (∑ i, M i*‖I i‖*ε i)*‖x‖ := by
    conv_lhs => rw [hEq]
    apply (norm_add_le _ _).trans
    refine add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_)
    · unfold K
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hOne i
    · rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ hTwo i
  have h := hK.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hSmall (norm_nonneg x)))
  change ‖x‖ ≤ (2*K)*‖D x‖
  linarith

end JainFirst.Native.StripAnalysis
