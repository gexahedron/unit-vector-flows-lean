module

public import JainFirst.Native.StripAnalysis.StripFiniteFibreSpliceLeft
public import JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice

/-! Two-sided inversion in the original weighted norm from the two local commutator estimates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "Y" => StripLp (E := V) p
local notation "W[" δ "," P "]" => StripW1p δ P p

theorem fixedWeight_splice_inverse
    {ι : Type} [Fintype ι] (δ : ℝ) (P : ι → Planes) (Q : ℝ → Planes)
    (a : ℝ → ι → ℝ) (A : ℝ → Symbol) (A₀ : ι → Symbol)
    (I : ∀ i, Y →L[ℝ] W[0,P i])
    (hI : ∀ i, (stripJetOperator 0 (P i) p (A₀ i)).comp (I i) = ContinuousLinearMap.id ℝ Y)
    (hJ : ∀ i x, I i (stripJetOperator 0 (P i) p (A₀ i) x) = x)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : V, A R z (0,v,0) = v)
    (B₀ B₁ : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hLocal : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a R i)) (Q R))
        (C : ∀ i, StripFibreMap (Q R) (shiftedStripPlanes (P i) (a R i))),
        (∀ᵐ z ∂ν, ∀ v : V, ∑ i, (B i).toFun z ((C i).toFun z v) = v) ∧
        (∀ i, ‖(B i).sourceMap 0 p‖ ≤ B₀ ∧ ‖(C i).targetMap p‖ ≤ B₁) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(stripSmoothWeightSpliceSymbol (A R) δ z).comp (stripFibreJetField (B i).toFun z) -
            ((B i).toFun z).comp (A₀ i (z+(a R i,0)))‖ ≤ ε) ∧
        (∀ i, ∀ᵐ z ∂ν,
          ‖(A₀ i (z+(a R i,0))).comp (stripFibreJetField (C i).toFun z) -
            ((C i).toFun z).comp (stripSmoothWeightSpliceSymbol (A R) δ z)‖ ≤ ε)) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ F : Y →L[ℝ] W[δ,Q R],
      (stripJetOperator δ (Q R) p (A R)).comp F = ContinuousLinearMap.id ℝ Y ∧
      F.comp (stripJetOperator δ (Q R) p (A R)) = ContinuousLinearMap.id ℝ _ ∧ ‖F‖ ≤ M := by
  classical
  obtain ⟨M,hM,hRight⟩ := exists_uniform_fixedWeight_nativeSplice_rightInverse p δ P Q a A A₀ I hI
    hA B₀ B₁ hB₀ hB₁ (by
      intro ε hε
      filter_upwards [hLocal ε hε] with R hR
      obtain ⟨B,C,hp,hb,hc,_⟩ := hR
      exact ⟨B,C,hp,hb,hc⟩)
  let n := ∑ i, B₀ * ‖I i‖
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ ↦ mul_nonneg hB₀ (norm_nonneg (I i))
  let ε := (2*(n+1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [hRight,hLocal ε hε] with R hr hl
  obtain ⟨F,hF,hb⟩ := hr
  obtain ⟨B,C,hp,hbc,_,hc⟩ := hl
  have hsmall : (∑ i, ‖(B i).sourceMap 0 p‖ * ‖I i‖ * ε) ≤ 1/2 := by
    refine le_trans (b := ∑ i, B₀ * ‖I i‖ * ε)
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbc i).1 (norm_nonneg (I i))) hε.le) ?_
    rw [← Finset.sum_mul]
    change n * (2*(n+1))⁻¹ ≤ 1/2
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity : 0 < 2*(n+1))).2
    linarith
  let D := stripJetOperator δ (Q R) p (A R)
  have hz (x : W[δ,Q R]) (hx : D x = 0) : x = 0 := by
    let G := stripWeightGauge δ 0 (Q R) p
    have hg := DFunLike.congr_fun
      (stripJetOperator_smoothWeightSplice_gauge (Q R) p (A R) δ (hA R)) x
    change stripJetOperator 0 (Q R) p (stripSmoothWeightSpliceSymbol (A R) δ) (G x) =
      stripWeightTargetGauge (V := V) δ p (D x) at hg
    rw [hx,map_zero] at hg
    have H := norm_le_of_jointStripSpliceSlice p P (Q R) (a R) B C
      (stripSmoothWeightSpliceSymbol (A R) δ) A₀ I hp (fun _ ↦ ε) (fun _ ↦ hε.le)
      hc hsmall (G x) (fun i ↦ hJ i _)
    rw [hg,norm_zero,mul_zero] at H
    exact G.injective ((norm_le_zero_iff.mp H).trans (map_zero G).symm)
  refine ⟨F,hF,?_,hb⟩
  apply ContinuousLinearMap.ext
  intro x
  change F (D x) = x
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hF (D x))

end JainFirst.Native.StripAnalysis
