module

public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripJetCompactPotentialIndex
public import JainFirst.Native.StripAnalysis.Rellich
import all JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Native.StripAnalysis.Rellich

/-! Exact fixed-weight transport at the two signed asymptotic ends. The
smooth transport of the original growing weight differs from the signed
constant at infinity by a uniformly vanishing, not exponential, potential. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance continuationWeight_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance continuationWeight_one_le_coe_four : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) :=
  ⟨by norm_num⟩

/-- At the negative end this is exactly `-δ`, and at the positive end
exactly `δ`; the interpolation changes only a compact core. -/
def signedWeight (δ s : ℝ) : ℝ :=
  δ * (2 * Real.smoothTransition s - 1)

theorem signedWeight_of_nonpos (δ : ℝ) {s : ℝ} (hs : s ≤ 0) : signedWeight δ s = -δ := by
  rw [signedWeight, Real.smoothTransition.zero_of_nonpos hs]
  ring

theorem signedWeight_of_one_le (δ : ℝ) {s : ℝ} (hs : 1 ≤ s) : signedWeight δ s = δ := by
  rw [signedWeight, Real.smoothTransition.one_of_one_le hs]
  ring

theorem continuous_signedWeight (δ : ℝ) : Continuous (signedWeight δ) :=
  continuous_const.mul ((continuous_const.mul Real.smoothTransition.continuous).sub continuous_const)

theorem abs_signedWeight_le (δ s : ℝ) (hδ : 0 ≤ δ) : |signedWeight δ s| ≤ δ := by
  rw [signedWeight, abs_mul, abs_of_nonneg hδ]
  apply mul_le_of_le_one_right hδ
  apply abs_le.mpr
  constructor <;> linarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s]

private def smoothSignedWeightCorrection (δ : ℝ) (z : Point) : V →L[ℝ] V :=
  (signedWeight δ z.1 - stripWeightLogDerivative δ z.1) • ContinuousLinearMap.id ℝ V

private theorem abs_signedWeight_correction_tail {δ : ℝ} (hδ : 0 ≤ δ)
    (n : ℕ) (s : ℝ) (hs : (n : ℝ) < |s|) :
    |signedWeight δ s - stripWeightLogDerivative δ s| ≤ 2 * δ / (max 1 (n : ℝ)) ^ 2 := by
  by_cases hn : n = 0
  · subst n
    simpa using (abs_sub _ _).trans (by
      have h := abs_stripWeightLogDerivative_le δ s
      rw [abs_of_nonneg hδ] at h
      linarith [abs_signedWeight_le δ s hδ])
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have heq : signedWeight δ s = if 0 ≤ s then δ else -δ := by
    split_ifs with h
    · rw [abs_of_nonneg h] at hs
      exact signedWeight_of_one_le δ (h1.trans hs.le)
    · exact signedWeight_of_nonpos δ (le_of_not_ge h)
  have he := abs_stripWeightLogDerivative_sub_directional_le hδ
    (by intro h; rw [h, abs_zero] at hs; exact (not_lt_of_ge (Nat.cast_nonneg n)) hs : s ≠ 0)
  rw [heq, abs_sub_comm, max_eq_right h1]
  refine he.trans ?_
  have hsq : (n : ℝ)^2 ≤ |s|^2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hs.le 2
  exact (div_le_div_of_nonneg_left hδ (by positivity) hsq).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Once an unweighted full operator with the two exact signed end shifts
has a compact parametrix, its Fredholmness transfers to the original
physical derivative on the original weighted completion. -/
theorem isFredholm_originalWeight_of_signedModel
    (δ : ℝ) (hδ : 0 ≤ δ) (P : Planes) (J S : Point → V →L[ℝ] V)
    (M N : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hN : ∀ᵐ z ∂ν, ∀ q : Jet,
      N z q = q.2.1 + J z q.2.2 + S z q.1 - signedWeight δ z.1 • q.1)
    (hFred : (stripJetOperator 0 P 4 N).IsFredholm) :
    (stripJetOperator δ P 4 M).IsFredholm := by
  let C := smoothSignedWeightCorrection (V := V) δ
  have hCc : Continuous C := ((continuous_signedWeight δ).sub
    (continuous_stripWeightLogDerivative δ)).comp continuous_fst |>.smul continuous_const
  have hCb (z : Point) : ‖C z‖ ≤ 2 * δ := by
    change ‖(signedWeight δ z.1 - stripWeightLogDerivative δ z.1) •
      ContinuousLinearMap.id ℝ V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    have h := abs_stripWeightLogDerivative_le δ z.1
    rw [abs_of_nonneg hδ] at h
    calc
      _ ≤ |signedWeight δ z.1 - stripWeightLogDerivative δ z.1| :=
        mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
      _ ≤ _ := (abs_sub _ _).trans (by linarith [abs_signedWeight_le δ z.1 hδ])
  let hmem : MemLp C ∞ ν := memLp_top_of_bound hCc.aestronglyMeasurable _ (ae_of_all _ hCb)
  let A := hmem.toLp C
  have hvan (n : ℕ) : ∀ᵐ z ∂ν, (n : ℝ) < |z.1| →
      ‖A z‖ ≤ 2 * δ / (max 1 (n : ℝ)) ^ 2 := by
    filter_upwards [hmem.coeFn_toLp] with z hz hs
    change A z = C z at hz
    rw [hz]
    change ‖(signedWeight δ z.1 - stripWeightLogDerivative δ z.1) • ContinuousLinearMap.id ℝ V‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans
      (abs_signedWeight_correction_tail hδ n z.1 hs)
  have hlim : Tendsto (fun n : ℕ ↦ 2 * δ / (max 1 (n : ℝ)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_atTop_mono (fun n : ℕ ↦ le_max_right 1 (n : ℝ)) tendsto_natCast_atTop_atTop))
  have hComp := isCompactOperator_stripGrowingValue_mul_of_vanishing
    0 le_rfl P (p := (4 : ℝ≥0)) (by norm_num) A _ (fun n ↦ by positivity) hlim hvan
  have hCoeff : ∀ᵐ z ∂ν, ∀ q : Jet, stripSmoothWeightSpliceSymbol M δ z q = N z q + A z q.1 := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae M δ, hM, hN, hmem.coeFn_toLp]
      with z hWeight hM' hN' hA
    intro q
    change A z = C z at hA
    rw [hWeight, hM', hN', hA]
    have hCval : C z q.1 = (signedWeight δ z.1 - stripWeightLogDerivative δ z.1) • q.1 := rfl
    rw [hCval, sub_smul]
    abel
  have hF := (fredholm_index_stripJetOperator_of_compact_potential_difference
    0 P 4 (stripSmoothWeightSpliceSymbol M δ) N A hCoeff
    (by simpa only [ENNReal.coe_ofNat, stripGrowingValueL] using hComp) hFred).1
  let T := stripWeightTargetGauge (V := V) δ 4
  have hslot : ∀ᵐ z ∂ν, ∀ v : V, M z (0, v, 0) = v := hM.mono
    (fun z hz v ↦ by rw [hz]; simp)
  have hEq := stripJetOperator_smoothWeightSplice_gauge P 4 M δ hslot
  apply (ContinuousLinearMap.isFredholm_equiv_comp (f' := T)).1
  rw [← hEq]
  exact ContinuousLinearMap.isFredholm_comp_equiv.2 hF

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.isFredholm_originalWeight_of_signedModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isFredholm_originalWeight_of_signedModel

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
