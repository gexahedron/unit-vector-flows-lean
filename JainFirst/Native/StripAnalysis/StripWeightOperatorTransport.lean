module

public import JainFirst.Native.BlockF2WeightGauge
public import JainFirst.Native.StripAnalysis.JetOperator
public import JainFirst.StripGluingInverse
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Floer.V5.Native.Fredholm2Weights

/-! Smooth reweighting of the actual strip operator with unit longitudinal
symbol. Its error is independent of the transverse and zeroth-order terms. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block
open JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Coeff" => (Lp (Jet →L[ℝ] E) ∞ ν)

/-- The genuine raw-jet operators at two weights are conjugate up to the
explicit logarithmic derivative term. -/
theorem stripJetOperator_weightGauge (δ₁ δ₂ : ℝ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Coeff)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v) :
    (stripJetOperator δ₂ P p A - stripWeightCorrection δ₂ (δ₁ - δ₂) P p).comp
        (stripWeightGauge δ₁ δ₂ P p).toContinuousLinearMap =
      (stripWeightTargetGauge (δ₁ - δ₂) p).toContinuousLinearMap.comp
        (stripJetOperator δ₁ P p A) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let y := stripWeightGauge δ₁ δ₂ P p x
  let η := δ₁ - δ₂
  let D₁ := stripJetOperator δ₁ P p A
  let D₂ := stripJetOperator δ₂ P p A
  let C := stripWeightCorrection δ₂ η P p
  let T : StripLp (E := E) p ≃L[ℝ] StripLp (E := E) p := stripWeightTargetGauge η p
  change (D₂ y - C y : StripLp p) =ᵐ[ν] T (D₁ x)
  filter_upwards [Lp.coeFn_sub (D₂ y) (C y),stripJetOperator_ae δ₂ P p A y,
    stripWeightCorrection_ae δ₂ η P p y,stripWeightTargetGauge_ae η p (D₁ x),
    stripJetOperator_ae δ₁ P p A x,stripWeightGauge_ae δ₁ δ₂ P p x,hA]
    with z hsub h₁ hC hT h₂ hy hSlot
  let a := Real.exp (η * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|))
  let b := stripWeightLogDerivative η z.1
  let w : Jet := x.val z
  have hw : (w.1,w.2.1 + b • w.1,w.2.2) = w + b • (0,w.1,0) := by
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  change y.val z = a • (w.1,w.2.1 + b • w.1,w.2.2) at hy
  change D₂ y z = A z (y.val z) at h₁
  change D₁ x z = A z w at h₂
  change C y z = b • (y.val z).1 at hC
  change T (D₁ x) z = a • D₁ x z at hT
  rw [hsub,Pi.sub_apply,h₁,hC,hT,h₂,hy,hw]
  simp only [map_smul,map_add,Prod.smul_fst,Prod.fst_add,hSlot]
  module

/-- The smooth change of weight is uniformly bounded on all three raw
slots and all moving trace spaces. -/
theorem norm_stripWeightGauge_le (δ₁ δ₂ : ℝ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖(stripWeightGauge δ₁ δ₂ P p).toContinuousLinearMap‖ ≤
      Real.exp |δ₁ - δ₂| * (1 + |δ₁ - δ₂|) := by
  let η := δ₁ - δ₂
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := stripWeightGauge δ₁ δ₂ P p x
  change ‖y.val‖ ≤ (Real.exp |η| * (1 + |η|)) * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stripWeightGauge_ae δ₁ δ₂ P p x] with z hz
  change y.val z = weightRatio η z • weightJet (stripWeightLogDerivative η z.1) (x.val z) at hz
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos (weightRatio_pos η z)]
  calc
    _ ≤ Real.exp |η| * ((1 + |η|) * ‖x.val z‖) := by
      refine mul_le_mul (weightRatio_le η z) ?_ (norm_nonneg _) (Real.exp_pos _).le
      exact (norm_weightJet_le _ _).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (abs_stripWeightLogDerivative_le η z.1)) (norm_nonneg _))
    _ = _ := by ring

/-- The equation target changes by the same bounded weight ratio. -/
theorem norm_stripWeightTargetGauge_le (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖(stripWeightTargetGauge (V := E) η p).toContinuousLinearMap‖ ≤ Real.exp |η| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stripWeightTargetGauge_ae η p x] with z hz
  change stripWeightTargetGauge η p x z = weightRatio η z • x z at hz
  change ‖stripWeightTargetGauge η p x z‖ ≤ Real.exp |η| * ‖x z‖
  rw [hz,norm_smul,Real.norm_eq_abs,abs_of_pos (weightRatio_pos η z)]
  exact mul_le_mul_of_nonneg_right (weightRatio_le η z) (norm_nonneg _)

variable [CompleteSpace E]

/-- A uniform unweighted right inverse gives a uniform right inverse in
the original two-ended norm at sufficiently small common weight. The
bound has no dependence on the location of the component cores. -/
theorem exists_rightInverse_weighted_of_unweighted (δ : ℝ) (P : Planes)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Coeff)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v)
    (Q₀ : StripLp (E := E) p →L[ℝ] StripW1p 0 P p)
    (hQ₀ : (stripJetOperator 0 P p A).comp Q₀ = ContinuousLinearMap.id ℝ _)
    {B : ℝ} (hQ : ‖Q₀‖ ≤ B) (hδ : |δ| * B ≤ 1/2) :
    ∃ Q : StripLp (E := E) p →L[ℝ] StripW1p δ P p,
      (stripJetOperator δ P p A).comp Q = ContinuousLinearMap.id ℝ _ ∧
      ‖Q‖ ≤ 2 * B * Real.exp (2 * |δ|) * (1 + |δ|) := by
  let D₀ := stripJetOperator 0 P p A
  let Dδ := stripJetOperator δ P p A
  let C := stripWeightCorrection 0 δ P p
  let G := stripWeightGauge δ 0 P p
  let T : StripLp (E := E) p ≃L[ℝ] StripLp (E := E) p := stripWeightTargetGauge δ p
  have hG : (D₀ - C).comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp Dδ := by
    simpa only [D₀,Dδ,C,G,T,sub_zero] using stripJetOperator_weightGauge δ 0 P p A hA
  have hError : (D₀ - C).comp Q₀ - ContinuousLinearMap.id ℝ _ = -(C.comp Q₀) := by
    rw [ContinuousLinearMap.sub_comp,hQ₀]
    abel
  have hSmall : ‖(D₀ - C).comp Q₀ - ContinuousLinearMap.id ℝ _‖ ≤ 1/2 := by
    rw [hError,norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (norm_stripWeightCorrection_le 0 δ P p) hQ (norm_nonneg Q₀) (abs_nonneg _)).trans hδ)
  obtain ⟨Q',hQ',hNorm⟩ := StripGluing.exists_rightInverse_of_approx_half (D₀ - C) Q₀ hSmall
  let Q := G.symm.toContinuousLinearMap.comp (Q'.comp T.toContinuousLinearMap)
  refine ⟨Q,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply T.injective
    have hE := DFunLike.congr_fun hG (Q y)
    have hEq : G (Q y) = Q' (T y) := G.apply_symm_apply _
    change (D₀ - C) (G (Q y)) = T (Dδ (Q y)) at hE
    change T (Dδ (Q y)) = T y
    rw [← hE,hEq]
    exact DFunLike.congr_fun hQ' (T y)
  have hInv : G.symm.toContinuousLinearMap = (stripWeightGauge 0 δ P p).toContinuousLinearMap := rfl
  have hInvNorm : ‖G.symm.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) := by
    rw [hInv]
    simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ P p
  have hTN : ‖T.toContinuousLinearMap‖ ≤ Real.exp |δ| := norm_stripWeightTargetGauge_le δ p
  have hQN : ‖Q'‖ ≤ 2 * B := hNorm.trans (by gcongr)
  have hNB : 0 ≤ 2 * B := (norm_nonneg Q').trans hQN
  calc
    ‖Q‖ ≤ ‖G.symm.toContinuousLinearMap‖ * (‖Q'‖ * ‖T.toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (Real.exp |δ| * (1 + |δ|)) * ((2 * B) * Real.exp |δ|) := by gcongr
    _ = _ := by rw [show 2 * |δ| = |δ| + |δ| by ring, Real.exp_add]; ring

end JainFirst.Native.StripAnalysis
