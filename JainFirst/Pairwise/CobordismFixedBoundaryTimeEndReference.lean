module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-!
# The exact variable principal reference of a fixed-boundary strip tail

A small perturbation of the true nonautonomous end inverse allows the whole
variable Fréchet principal field, transported by the actual real boundary
frame, to be kept unchanged on the remote strip. The value slot of this
reference is zero; it is not asserted to vanish for the actual section.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Symbol" => (Jet →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem continuousOn_fixedBoundary_principalSplice
    (out : Bool) (start R : ℝ) (hR : start < R) (J₀ J : Point → Endo)
    (h₀ : ContinuousOn J₀ openStrip)
    (hJ : ContinuousOn J {q | q ∈ openStrip ∧ start < signedStripTailLength out q}) :
    ContinuousOn (fun q ↦ J₀ q + stripTailModelCutoff out R q • (J q - J₀ q)) openStrip := by
  have hLen := (contDiff_signedStripTailLength out).continuous
  have hχ := (contDiff_stripTailModelCutoff out R).continuous
  have hStrip : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hRegion : IsOpen {z | z ∈ openStrip ∧ start < signedStripTailLength out z} :=
    hStrip.inter (isOpen_lt continuous_const hLen)
  apply h₀.add
  intro z hz
  by_cases h : start < signedStripTailLength out z
  · have hJ' := hJ.continuousAt (hRegion.mem_nhds ⟨hz, h⟩)
    have h₀' := h₀.continuousAt (hStrip.mem_nhds hz)
    exact (hχ.continuousAt.smul (hJ'.sub h₀')).continuousWithinAt
  · have hzR : signedStripTailLength out z < R := (le_of_not_gt h).trans_lt hR
    have hZero : (fun q ↦ stripTailModelCutoff out R q • (J q - J₀ q)) =ᶠ[𝓝 z]
        (fun _ : Point ↦ (0 : Endo)) := by
      filter_upwards [(isOpen_lt hLen continuous_const).mem_nhds hzR] with w hw
      have hwR : signedStripTailLength out w < R := hw
      simp [stripTailModelCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hwR.le)]
    exact ((continuousAt_congr hZero).2 continuousAt_const).continuousWithinAt

private theorem norm_fixedBoundary_principalSymbol_sub_le (J K : Endo) :
    ‖stripCRJetCoefficient J 0 - stripCRJetCoefficient K 0‖ ≤ ‖J - K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hEq : (stripCRJetCoefficient J 0 - stripCRJetCoefficient K 0) v = (J - K) v.2.2 := by
    simp only [sub_apply, stripCRJetCoefficient_apply,
      zero_apply, add_zero]
    abel
  rw [hEq]
  exact ((J - K).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _))

private theorem fixedBoundary_splice_principalSymbol
    (out : Bool) (R : ℝ) (J₀ J : Point → Endo) (z : Point) (v : Jet) :
    cobordismFixedBoundary_timeEndSplice out R
      (fun q ↦ stripCRJetCoefficient (J₀ q) 0) (fun q ↦ stripCRJetCoefficient (J q) 0) z v =
      v.2.1 + (J₀ z + stripTailModelCutoff out R z • (J z - J₀ z)) v.2.2 := by
  simp only [cobordismFixedBoundary_timeEndSplice, add_apply,
    smul_apply, sub_apply,
    stripCRJetCoefficient_apply, zero_apply, add_zero]
  have h : v.2.1 + J z v.2.2 - (v.2.1 + J₀ z v.2.2) = J z v.2.2 - J₀ z v.2.2 := by abel
  rw [h, add_assoc]

variable [CompleteSpace V]

/-- On the far end this invertible model has exactly the transported full
principal field. It still has the original `∂s` coefficient and no value
term on its entire fixed-plane domain. -/
theorem exists_cobordismFixedBoundary_timeEndReference
    (out : Bool) (start δ : ℝ) (P : Planes) (J₀ J : Point → Endo) (M₀ : Lp Symbol ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + J₀ z q.2.2)
    (h₀ : ContinuousOn J₀ openStrip)
    (hJ : ContinuousOn J {q | q ∈ openStrip ∧ start < signedStripTailLength out q})
    (h₀b : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J₀ z‖ ≤ L)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, start < signedStripTailLength out z → ‖J z‖ ≤ L)
    (hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖J q - J₀ q‖ ≤ ε)
    (hInv : (stripJetOperator δ P 4 M₀).IsInvertible) :
    ∃ (R : ℝ) (K : Point → Endo) (M : Lp Symbol ∞ ν), start < R ∧
      ContinuousOn K openStrip ∧ (∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖K z‖ ≤ L) ∧
      (∀ z, R < signedStripTailLength out z → K z = J z) ∧
      (∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + K z q.2.2) ∧
      (stripJetOperator δ P 4 M).IsInvertible := by
  let A₀ (z : Point) := stripCRJetCoefficient (J₀ z) 0
  let A (z : Point) := stripCRJetCoefficient (J z) 0
  have hA₀ : ContinuousOn A₀ openStrip :=
    (continuousOn_const.add (h₀.clm_comp continuousOn_const)).add continuousOn_const
  have hA : ContinuousOn A {q | q ∈ openStrip ∧ start < signedStripTailLength out q} :=
    (continuousOn_const.add (hJ.clm_comp continuousOn_const)).add continuousOn_const
  have ha : (M₀ : Point → Symbol) =ᵐ[ν] A₀ := hM₀.mono (fun z hz ↦ by
    apply ContinuousLinearMap.ext
    intro v
    simp [A₀, stripCRJetCoefficient_apply, hz])
  have hClose' (ε : ℝ) (hε : 0 < ε) : ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖A q - A₀ q‖ ≤ ε := by
    obtain ⟨L, hL⟩ := hClose ε hε
    exact ⟨L, fun q hq hdepth ↦ (norm_fixedBoundary_principalSymbol_sub_le _ _).trans (hL q hq hdepth)⟩
  obtain ⟨R, hR, M, hM, hInvM⟩ := exists_cobordismFixedBoundary_invertible_timeEndSplice
    out start δ P A₀ A M₀ ha hA₀ hA hClose' hInv
  let K (z : Point) := J₀ z + stripTailModelCutoff out R z • (J z - J₀ z)
  have hRs : start < R := by linarith
  refine ⟨R + 1, K, M, by linarith,
    continuousOn_fixedBoundary_principalSplice out start R hRs J₀ J h₀ hJ, ?_, ?_, ?_, hInvM⟩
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
  · filter_upwards [hM] with z hz
    intro v
    rw [hz]
    exact fixedBoundary_splice_principalSymbol out R J₀ J z v

end JainFirst.Pairwise
