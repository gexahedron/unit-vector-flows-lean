module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedEnd
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference

/-! The retained spectral inverse allows truncating the actual transported
principal field on either signed tail. This preserves the full signed
operator rather than freezing its generally time-dependent principal. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis
open ContinuousLinearMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance continuationSignedReference_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The extension is exactly the transported principal on its signed tail,
with no smallness requirement on the already selected weight shift. -/
theorem exists_signedTimeEndReference
    (out : Bool) (start a : ℝ) (P : Planes) (J₀ J S₀ : Point → Endo)
    (M₀ : Lp Symbol ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + J₀ z q.2.2 + S₀ z q.1)
    (h₀ : ContinuousOn J₀ Floer.openStrip) (hS₀ : ContinuousOn S₀ Floer.openStrip)
    (hJ : ContinuousOn J {q | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q})
    (h₀b : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖J₀ z‖ ≤ L)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip,
      start < signedStripTailLength out z → ‖J z‖ ≤ L)
    (hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ Floer.openStrip,
      L < signedStripTailLength out q → ‖J q - J₀ q‖ ≤ ε)
    (hInv : (stripJetOperator 0 P 4 (stripDirectionalSymbol M₀ a)).IsInvertible) :
    ∃ (R : ℝ) (K : Point → Endo) (M : Lp Symbol ∞ ν), start < R ∧
      ContinuousOn K Floer.openStrip ∧
      (∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖K z‖ ≤ L) ∧
      (∀ z, R < signedStripTailLength out z → K z = J z) ∧
      (∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + K z q.2.2 + S₀ z q.1) ∧
      (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsInvertible := by
  let S (z : Point) : Endo := S₀ z - a • ContinuousLinearMap.id ℝ V
  let A₀ (z : Point) := stripCRJetCoefficient (J₀ z) (S z)
  let A (z : Point) := stripCRJetCoefficient (J z) (S z)
  have hS : ContinuousOn S Floer.openStrip := hS₀.sub continuousOn_const
  have hA₀ : ContinuousOn A₀ Floer.openStrip :=
    (continuousOn_const.add (h₀.clm_comp continuousOn_const)).add
      (hS.clm_comp continuousOn_const)
  have hST : ContinuousOn S {q | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} :=
    hS.mono (fun _ hz ↦ hz.1)
  have hA : ContinuousOn A {q | q ∈ Floer.openStrip ∧ start < signedStripTailLength out q} :=
    (continuousOn_const.add (hJ.clm_comp continuousOn_const)).add
      (hST.clm_comp continuousOn_const)
  have ha : (stripDirectionalSymbol M₀ a : Point → Symbol) =ᵐ[ν] A₀ := by
    filter_upwards [hM₀, stripDirectionalSymbol_ae M₀ a] with z hM hD
    apply ContinuousLinearMap.ext
    intro q
    change (stripDirectionalSymbol M₀ a) z q = stripCRJetCoefficient (J₀ z) (S z) q
    rw [hD, hM, stripCRJetCoefficient_apply]
    simp only [S, sub_apply, smul_apply, id_apply]
    abel
  have hClose' (ε : ℝ) (hε : 0 < ε) : ∃ L : ℝ, ∀ q ∈ Floer.openStrip,
      L < signedStripTailLength out q → ‖A q - A₀ q‖ ≤ ε := by
    obtain ⟨L, hL⟩ := hClose ε hε
    refine ⟨L, fun q hq hdepth ↦ ?_⟩
    have hEq : A q - A₀ q = stripCRJetCoefficient (J q) 0 - stripCRJetCoefficient (J₀ q) 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [A, A₀, sub_apply, stripCRJetCoefficient_apply, zero_apply, add_zero]
      abel
    rw [hEq]
    exact (norm_fixedBoundary_principalSymbol_sub_le (J q) (J₀ q)).trans (hL q hq hdepth)
  obtain ⟨R, hR, E, hE, hIv⟩ := exists_cobordismFixedBoundary_invertible_timeEndSplice
    out start 0 P A₀ A (stripDirectionalSymbol M₀ a) ha hA₀ hA hClose' hInv
  let K (z : Point) := J₀ z + stripTailModelCutoff out R z • (J z - J₀ z)
  have hRs : start < R := by linarith
  let M := stripDirectionalSymbol E (-a)
  refine ⟨R + 1, K, M, by linarith,
    continuousOn_fixedBoundary_principalSplice out start R hRs J₀ J h₀ hJ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨L₀, hL₀, H₀⟩ := h₀b
    obtain ⟨L₁, hL₁, H₁⟩ := hJb
    refine ⟨L₀ + (L₁ + L₀), by positivity, ?_⟩
    intro z hz
    by_cases h : signedStripTailLength out z ≤ R
    · simpa [K, stripTailModelCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)] using
        (H₀ z hz).trans (le_add_of_nonneg_right (add_nonneg hL₁ hL₀))
    · have hdepth := hRs.trans (lt_of_not_ge h)
      apply (norm_add_le _ _).trans (add_le_add (H₀ z hz) ?_)
      rw [norm_smul, Real.norm_eq_abs, stripTailModelCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((norm_sub_le _ _).trans (add_le_add (H₁ z hz hdepth) (H₀ z hz)))
  · intro z hz
    dsimp [K]
    rw [stripTailModelCutoff, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    abel
  · filter_upwards [hE, stripDirectionalSymbol_ae E (-a)] with z hz hMz v
    rw [hMz, hz]
    simp only [cobordismFixedBoundary_timeEndSplice, A₀, A, K, add_apply, smul_apply,
      sub_apply, stripCRJetCoefficient_apply, S, id_apply, neg_smul]
    abel
  · have hCancel := stripDirectionalSymbol_neg_cancel E (-a)
    rw [neg_neg] at hCancel
    change (stripJetOperator 0 P 4 (stripDirectionalSymbol (stripDirectionalSymbol E (-a)) a)).IsInvertible
    exact hCancel.symm ▸ hIv

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
