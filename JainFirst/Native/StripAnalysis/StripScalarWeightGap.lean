module

public import JainFirst.Native.StripAnalysis.StripScalarAngleGauge
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import JainFirst.Native.StripAnalysis.Rellich

/-! Fredholmness on the native scalar completion throughout the actual spectral gap. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripWeightGauge stripWeightGauge_ae stripWeightTargetGauge
  stripWeightTargetGauge_ae stripWeightLogDerivative abs_stripWeightLogDerivative_le
  smoothHeight abs_le_smoothHeight smoothHeight_le_abs_add_one smoothHeight_pos
  continuous_stripWeightLogDerivative)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (ℂ →L[ℝ] ℂ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "P" => scalarStripRealPlanes
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def logStripWeight (δ : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (stripWeightLogDerivative δ)
    (continuous_stripWeightLogDerivative δ) |δ| (abs_stripWeightLogDerivative_le δ)

private theorem logStripWeight_apply (δ s : ℝ) :
    logStripWeight δ s = stripWeightLogDerivative δ s := rfl

private theorem scalarStripOperator_weightGauge
    (q : ℝ →ᵇ ℝ) (δ : ℝ) :
    (scalarStripOperator (q - logStripWeight δ) 0 4).comp
      (stripWeightGauge δ 0 P 4).toContinuousLinearMap =
      (stripWeightTargetGauge δ 4).toContinuousLinearMap.comp (scalarStripOperator q δ 4) := by
  ext1 x
  apply Lp.ext
  let y := stripWeightGauge δ 0 P 4 x
  let D := scalarStripOperator q δ 4
  let D' := scalarStripOperator (q - logStripWeight δ) 0 4
  let T := stripWeightTargetGauge (V := ℂ) δ 4
  change D' y =ᵐ[ν] T (D x)
  filter_upwards [scalarStripOperator_ae (q - logStripWeight δ) 0 4 y, scalarStripOperator_ae q δ 4 x,
    stripWeightGauge_ae δ 0 P 4 x, stripWeightTargetGauge_ae δ 4 (D x)] with z hd' hd hy ht
  change D' y z = _ at hd'
  change D x z = _ at hd
  change y.val z = _ at hy
  change T (D x) z = _ at ht
  rw [hd', ht, hd, hy]
  simp only [sub_zero, sub_apply, logStripWeight_apply, Prod.smul_fst,
    Prod.smul_snd, Complex.real_smul, Complex.ofReal_sub]
  ring

private theorem norm_logStripWeight_sub_step {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) {s : ℝ}
    (hs : (n : ℝ) < |s|) :
    ‖scalarStripCrossingPotential δ hδ s - logStripWeight δ s‖ ≤ (2 * δ) / ((n : ℝ) + 1) := by
  by_cases hn : n = 0
  · subst n
    have h1 : ‖scalarStripCrossingPotential δ hδ s‖ ≤ δ := norm_scalarStripCrossing_le hδ s
    have h2 : ‖logStripWeight δ s‖ ≤ δ := by
      rw [logStripWeight_apply, Real.norm_eq_abs]
      exact (abs_stripWeightLogDerivative_le δ s).trans_eq (abs_of_nonneg hδ)
    simpa only [Nat.cast_zero, zero_add, div_one, two_mul] using
      (norm_sub_le (scalarStripCrossingPotential δ hδ s) (logStripWeight δ s)).trans (add_le_add h1 h2)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hH := smoothHeight_pos s
  have hL := abs_le_smoothHeight s
  have hU := smoothHeight_le_abs_add_one s
  have he : ‖scalarStripCrossingPotential δ hδ s - logStripWeight δ s‖ =
      δ * ((smoothHeight s - |s|) / smoothHeight s) := by
    rw [scalarStripCrossingPotential_apply, logStripWeight_apply, stripWeightLogDerivative,
      Real.norm_eq_abs]
    by_cases h : 0 ≤ s
    · rw [abs_of_nonneg h] at hs hL hU
      rw [abs_of_nonneg h, scalarStripCrossing_right δ (hn'.trans hs.le)]
      have hz : 0 ≤ δ - δ * (s / smoothHeight s) :=
        sub_nonneg.mpr (mul_le_of_le_one_right hδ ((div_le_one hH).2 hL))
      rw [abs_of_nonneg hz]
      field_simp
    · have hnₛ : s ≤ 0 := (lt_of_not_ge h).le
      rw [abs_of_nonpos hnₛ] at hs hL hU
      rw [abs_of_nonpos hnₛ, scalarStripCrossing_left δ (by linarith)]
      have hz : -δ - δ * (s / smoothHeight s) ≤ 0 := by
        have hq : -1 ≤ s / smoothHeight s := (le_div_iff₀ hH).mpr (by linarith)
        linarith [mul_le_mul_of_nonneg_left hq hδ]
      rw [abs_of_nonpos hz]
      field_simp
      ring
  calc
    _ = δ * ((smoothHeight s - |s|) / smoothHeight s) := he
    _ ≤ δ * (1 / smoothHeight s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hH.le) hδ
    _ = δ / smoothHeight s := by ring
    _ ≤ δ / (n : ℝ) :=
      div_le_div_of_nonneg_left hδ (by positivity) (hs.le.trans hL)
    _ ≤ (2 * δ) / ((n : ℝ) + 1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith

private theorem memLp_scalarPotential (c : ℝ →ᵇ ℝ) :
    MemLp (scalarStripPotential c) ∞ ν := by
  apply memLp_top_of_bound ((c.continuous.comp continuous_fst).smul continuous_const).aestronglyMeasurable ‖c‖
  exact ae_of_all _ fun z ↦ by
    change ‖c z.1 • ContinuousLinearMap.id ℝ ℂ‖ ≤ ‖c‖
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact c.norm_coe_le_norm _

private theorem isCompactOperator_scalarStripOperator_log_sub
    (q : ℝ →ᵇ ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsCompactOperator (scalarStripOperator (q - logStripWeight δ) 0 4 -
      scalarStripOperator (q - scalarStripCrossingPotential δ hδ) 0 4) := by
  let d := scalarStripCrossingPotential δ hδ - logStripWeight δ
  let C := (memLp_scalarPotential d).toLp (scalarStripPotential d)
  let L := (Lp.operatorMultiplication 4 C).comp (stripGrowingValueL 0 P 4)
  have he : scalarStripOperator (q - logStripWeight δ) 0 4 -
      scalarStripOperator (q - scalarStripCrossingPotential δ hδ) 0 4 = L := by
    ext1 x
    apply Lp.ext
    let A := scalarStripOperator (q - logStripWeight δ) 0 4
    let B := scalarStripOperator (q - scalarStripCrossingPotential δ hδ) 0 4
    change A x - B x =ᵐ[ν] L x
    filter_upwards [Lp.coeFn_sub (A x) (B x), scalarStripOperator_ae (q - logStripWeight δ) 0 4 x,
      scalarStripOperator_ae (q - scalarStripCrossingPotential δ hδ) 0 4 x,
      Lp.operatorMultiplication_ae C (stripGrowingValueL 0 P 4 x), (memLp_scalarPotential d).coeFn_toLp,
      stripGrowingValueL_ae 0 P 4 x] with z hz ha hb hmul hc hval
    change A x z = _ at ha
    change B x z = _ at hb
    change C z = _ at hc
    change L x z = _ at hmul
    rw [hz, Pi.sub_apply, ha, hb, hmul, hc, hval]
    simp only [d, scalarStripPotential, smul_apply, ContinuousLinearMap.id_apply,
      sub_apply, Complex.real_smul, Complex.ofReal_sub]
    ring
  rw [he]
  have hStep : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (show Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop from
      tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  apply isCompactOperator_stripGrowingValue_mul_of_vanishing 0 le_rfl P (p := (4 : ℝ≥0)) (by norm_num) C
    (fun n ↦ (2 * δ) / ((n : ℝ) + 1)) (fun _ ↦ by positivity) (hStep.const_div_atTop (2 * δ))
  intro n
  filter_upwards [(memLp_scalarPotential d).coeFn_toLp] with z hz ht
  change C z = _ at hz
  rw [hz, scalarStripPotential, norm_smul, ContinuousLinearMap.norm_id, mul_one]
  change ‖scalarStripCrossingPotential δ hδ z.1 - logStripWeight δ z.1‖ ≤ _
  exact norm_logStripWeight_sub_step hδ n ht

private theorem sin_ne_zero_of_scalarStripMode_gap {q c δ : ℝ}
    (hgap : ∀ k : ℤ, δ < |scalarStripModeRate k + q|) (hc : |c| ≤ δ) :
    Real.sin (q + c) ≠ 0 := by
  intro hs
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have he : scalarStripModeRate (-k) + q = -c := by
    simp only [scalarStripModeRate, Int.cast_neg, mul_neg]
    linarith
  have h := hgap (-k)
  rw [he, abs_neg] at h
  exact h.not_ge hc

/-- Every weight strictly inside both scalar modal gaps gives a Fredholm
operator on the literal growing W¹⁴ completion. The smooth weight gauge
shifts the plateau angles by opposite amounts on the two ends. -/
theorem isFredholm_scalarStripOperator_of_weight_gap
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ))
    {R left right δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hleft : ∀ s < -R, q s = left) (hright : ∀ s > R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    (scalarStripOperator q δ 4).IsFredholm := by
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  let p := q - scalarStripCrossingPotential δ hδ
  have hp : ContDiff ℝ ∞ (p : ℝ → ℝ) := hq.sub (contDiff_scalarStripCrossing δ)
  let R' := max R 1
  have hl : ∀ s < -R', p s = left + δ := by
    intro s hs
    rw [show p s = q s - scalarStripCrossing δ s from rfl,
      hleft s (hs.trans_le (neg_le_neg (le_max_left _ _))),
      scalarStripCrossing_left δ (hs.le.trans (neg_le_neg (le_max_right _ _)))]
    ring
  have hr : ∀ s > R', p s = right - δ := by
    intro s hs
    rw [show p s = q s - scalarStripCrossing δ s from rfl,
      hright s ((le_max_left _ _).trans_lt hs),
      scalarStripCrossing_right δ ((le_max_right _ _).trans hs.le)]
  obtain ⟨ε, hε, hPhys⟩ := exists_smallWeight_isFredholm_scalarStripAngled p hp
    (left + δ) (right - δ) R' (hR.trans (le_max_left _ _))
    (sin_ne_zero_of_scalarStripMode_gap hLeftGap (abs_of_nonneg hδ).le)
    (by simpa only [sub_eq_add_neg] using
      sin_ne_zero_of_scalarStripMode_gap hRightGap (show |-δ| ≤ δ by rw [abs_neg, abs_of_nonneg hδ]))
    hl hr
  have hFlat := (fredholm_index_scalarStripAngled_eq_operator p hp le_rfl hl hr
    (hPhys 0 le_rfl hε)).1
  let D := scalarStripOperator (q - logStripWeight δ) 0 4
  let D' := scalarStripOperator p 0 4
  have hK : IsCompactOperator (D - D') := isCompactOperator_scalarStripOperator_log_sub q hδ
  have hDim : D.IsFredholm := by
    have h := hFlat.add_of_isCompactOperator hK
    rwa [show D' + (D - D') = D by abel] at h
  have hComp := hDim.comp (stripWeightGauge δ 0 P 4).isFredholm
  change (D.comp (stripWeightGauge δ 0 P 4).toContinuousLinearMap).IsFredholm at hComp
  rw [show D = scalarStripOperator (q - logStripWeight δ) 0 4 from rfl, scalarStripOperator_weightGauge] at hComp
  exact ContinuousLinearMap.isFredholm_equiv_comp.mp hComp

end JainFirst.Native.StripAnalysis

