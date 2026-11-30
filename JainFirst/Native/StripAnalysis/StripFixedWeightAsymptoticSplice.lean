module

public import JainFirst.Native.StripAnalysis.StripFiniteFibreSplice
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice

/-! A uniform bound for a finite splice in the original fixed norm.
The local comparison goes through the entire smooth weight transition. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "Y" => StripLp (E := E) p
local notation "W[" δ "," P "]" => StripW1p δ P p

/-- The same chosen native weight works at every sufficiently long neck.
Local models are the two directional strips and the stationary neck with
its full transition. The inputs are bounds on their actual jet operators
and their genuine trace-preserving splice maps. -/
theorem exists_uniform_fixedWeight_nativeSplice_rightInverse
    {ι : Type} [Fintype ι] (δ : ℝ) (P : ι → Planes) (Q : ℝ → Planes)
    (a : ℝ → ι → ℝ) (A : ℝ → Symbol) (A₀ : ι → Symbol)
    (I : ∀ i, Y →L[ℝ] W[0,P i])
    (hI : ∀ i, (stripJetOperator 0 (P i) p (A₀ i)).comp (I i) = ContinuousLinearMap.id ℝ Y)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : E, A R z (0,v,0) = v)
    (B₀ B₁ : ℝ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hLocal : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a R i)) (Q R))
        (C : ∀ i, StripFibreMap (Q R) (shiftedStripPlanes (P i) (a R i))),
        (∀ᵐ z ∂ν, ∀ v : E, ∑ i, (B i).toFun z ((C i).toFun z v) = v) ∧
        (∀ i, ‖(B i).sourceMap 0 p‖ ≤ B₀ ∧ ‖(C i).targetMap p‖ ≤ B₁) ∧
        ∀ i, ∀ᵐ z ∂ν,
          ‖(stripSmoothWeightSpliceSymbol (A R) δ z).comp (stripFibreJetField (B i).toFun z) -
            ((B i).toFun z).comp (A₀ i (z+(a R i,0)))‖ ≤ ε) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∃ F : Y →L[ℝ] W[δ,Q R],
      (stripJetOperator δ (Q R) p (A R)).comp F = ContinuousLinearMap.id ℝ Y ∧ ‖F‖ ≤ M := by
  classical
  let n := ∑ i, ‖I i‖
  have hn : 0 ≤ n := Finset.sum_nonneg (fun i _ ↦ norm_nonneg (I i))
  let ε := (2*(n*B₁+1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  let L := 2*(B₀*(n*B₁))
  let K := Real.exp (2*|δ|)*(1+|δ|)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K*L+1,by positivity,?_⟩
  filter_upwards [hLocal ε hε] with R hR
  obtain ⟨B,C,hpart,hBounds,hComp⟩ := hR
  have hsmall : (∑ i, ε*(‖I i‖*‖(C i).targetMap p‖)) ≤ 1/2 := by
    calc
      _ ≤ ∑ i, ε*(‖I i‖*B₁) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBounds i).2 (norm_nonneg (I i))) hε.le
      _ = ε*(n*B₁) := by rw [← Finset.mul_sum,← Finset.sum_mul]
      _ ≤ 1/2 := by
        change (2*(n*B₁+1))⁻¹*(n*B₁) ≤ _
        rw [inv_mul_eq_div]
        apply (div_le_iff₀ (by positivity : 0 < 2*(n*B₁+1))).2
        linarith
  obtain ⟨U,hU,hNorm⟩ := exists_nativeFiniteFibreSplice_rightInverse p P (Q R) (a R) B C
    (stripSmoothWeightSpliceSymbol (A R) δ) A₀ I hI hpart (fun _ ↦ ε) (fun _ ↦ hε.le) hComp hsmall
  have hUbound : ‖U‖ ≤ L := by
    refine hNorm.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    calc
      _ ≤ ∑ i, B₀*(‖I i‖*B₁) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hBounds i).1 (mul_le_mul_of_nonneg_left (hBounds i).2 (norm_nonneg (I i))) (by positivity) hB₀
      _ = B₀*(n*B₁) := by rw [← Finset.mul_sum,← Finset.sum_mul]
  obtain ⟨F,hF,hNormF⟩ := exists_weightedRightInverse_of_smoothWeightSpliceSymbol
    (Q R) p (A R) δ (hA R) U hU
  refine ⟨F,hF,hNormF.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hUbound hK).trans (le_add_of_nonneg_right zero_le_one)

end JainFirst.Native.StripAnalysis
