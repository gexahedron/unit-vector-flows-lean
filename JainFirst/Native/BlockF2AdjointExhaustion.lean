module

public import JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.Floer.V5.Native.Fredholm2Shift
import all JainFirst.StripGluingSobolev
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Longitudinal exhaustion for homogeneous transverse fields

A classical field with finite `L⁴` value and vanishing constant Cauchy–Riemann
defect is zero. A cutoff at increasing longitudinal scale joins the genuine
compact test estimate to the unrestricted field.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.StripSobolev
open scoped ContDiff ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open JainFirst.Floer.V5.Native StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev Point := ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V} {form : SymplecticForm V}

omit [FiniteDimensional ℝ V] in
private theorem constantStripCRDefect_longitudinalCutoff
    {u : Point → V} (hu : Differentiable ℝ u)
    {ρ : ℝ → ℝ} {ρ' : ℝ → ℝ →L[ℝ] ℝ} (hρ : ∀ s, HasFDerivAt ρ (ρ' s) s)
    (z : Point) :
    constantStripCRDefect J (fun w ↦ ρ w.1 • u w) z =
      ρ z.1 • constantStripCRDefect J u z + ρ' z.1 1 • u z := by
  let q : Point → ℝ := fun w ↦ ρ w.1
  have hq : HasFDerivAt q ((ρ' z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (hρ z.1).comp z (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hd := (hq.smul (hu z).hasFDerivAt).fderiv
  have hfst₀ : ContinuousLinearMap.fst ℝ ℝ ℝ (1, 0) = 1 := rfl
  have hfst₁ : ContinuousLinearMap.fst ℝ ℝ ℝ (0, 1) = 0 := rfl
  change constantStripCRDefect J (q • u) z = _
  rw [constantStripCRDefect, constantStripCRDefect, hd]
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    hfst₀, hfst₁, map_zero, zero_smul, add_zero, map_smul, smul_add, q]
  abel

/-- The homogeneous constant strip equation has no nonzero classical transverse
solution with finite `L⁴` value. -/
theorem ae_eq_zero_of_memLp_homogeneousConstantStripFour
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsIsotropic F₀) (hL₁ : form.IsIsotropic F₁) (htrans : Disjoint F₀ F₁)
    {u : (ℝ × ℝ) → V} (hu : ContDiff ℝ 2 u)
    (hb₀ : ∀ s, u (s, 0) ∈ F₀) (hb₁ : ∀ s, u (s, 1) ∈ F₁)
    (hLp : MemLp u 4 stripMeasure) (hdu : constantStripCRDefect J u =ᵐ[stripMeasure] 0) :
    u =ᵐ[stripMeasure] 0 := by
  obtain ⟨C, hC, hbound⟩ := norm_valueL_le_shiftedStripDbar_four hg hL₀ hL₁ htrans
  obtain ⟨M, hM, hcut⟩ := exists_cutoff_fderiv_bound (E := ℝ)
  let uLp := hLp.toLp u
  let K := C * M * ‖uLp‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hC.le hM) (norm_nonneg _)
  have hwindow (L : ℕ) :
      ∀ᵐ z ∂stripMeasure, |z.1| ≤ (L : ℝ) → u z = 0 := by
    let S : Set Point := {z | |z.1| ≤ (L : ℝ)}
    have hS : MeasurableSet S := measurableSet_le continuous_fst.abs.measurable measurable_const
    have hSLp := hLp.indicator hS.nullMeasurableSet
    let b := hSLp.toLp (S.indicator u)
    have hEstimate (R : ℝ) (hR : 0 < R) (hLR : (L : ℝ) ≤ R) : ‖b‖ ≤ K / R := by
      obtain ⟨ρ, ρ', hρ, hρrange, hρone, hρzero, hρd, hρbound⟩ := hcut 0 R hR
      let f : Point → V := fun z ↦ ρ z.1 • u z
      have hf : ContDiff ℝ 2 f := ((hρ 2).comp contDiff_fst).smul hu
      have htest : f ∈ testSection F₀ F₁ := by
        refine mem_testSection_iff.2 ⟨hf, fun s ↦ F₀.smul_mem (ρ s) (hb₀ s),
          fun s ↦ F₁.smul_mem (ρ s) (hb₁ s), 3 * R, fun s t hs ↦ ?_⟩
        have hp : 2 * R < dist s 0 := by
          rw [Real.dist_0_eq_abs]
          linarith
        simp [f, hρzero s hp]
      let ξ : testSection F₀ F₁ := ⟨f, htest⟩
      let x := toW1p F₀ F₁ 4 ξ
      let A := valueL F₀ F₁ 4
      let D := shiftedStripDbar 0 F₀ F₁ 4 J.toLinearMap.toContinuousLinearMap
      have hx : (x.val : Point → V × V × V) =ᵐ[stripMeasure] jet f := testJet_ae F₀ F₁ 4 ξ
      have hA : A x =ᵐ[stripMeasure] f := by
        filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.val, hx]
          with z h₁ h₂
        change ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL 4 stripMeasure x.val) z = _
        rw [h₁, h₂]
        rfl
      have hD : D x =ᵐ[stripMeasure] constantStripCRDefect J f := by
        let read := shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap
        filter_upwards [read.coeFn_compLpL x.val, hx] with z h₁ h₂
        change (read.compLpL 4 stripMeasure x.val) z = _
        rw [h₁, h₂]
        simp [read, shiftedJetRead, constantStripCRDefect, stdComplexLineReal_eq,
          stdComplexLineImag_eq, jet_apply]
      have hbA : ‖b‖ ≤ ‖A x‖ := by
        have hB : b =ᵐ[stripMeasure] S.indicator u := hSLp.coeFn_toLp
        have := Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) (f := b) (g := A x) (by
          filter_upwards [hB, hA] with z hzB hzA
          change b z = _ at hzB
          change A x z = _ at hzA
          rw [hzB, hzA, one_mul]
          by_cases hz : z ∈ S
          · have h₁ : ρ z.1 = 1 :=
              hρone z.1 (by simpa [Metric.mem_closedBall, Real.dist_0_eq_abs]
                using (show |z.1| ≤ (L : ℝ) from hz).trans hLR)
            rw [indicator_of_mem hz, show f z = u z by simp [f, h₁]]
          · rw [indicator_of_notMem hz]
            simpa only [norm_zero] using norm_nonneg (f z))
        rwa [one_mul] at this
      have hDnorm : ‖D x‖ ≤ (M * R⁻¹) * ‖uLp‖ := by
        have hU : uLp =ᵐ[stripMeasure] u := hLp.coeFn_toLp
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [hD, hdu, hU] with z hzD hz0 hzU
        change D x z = _ at hzD
        change uLp z = _ at hzU
        rw [hzD, hzU]
        have hp : constantStripCRDefect J f z =
            ρ z.1 • constantStripCRDefect J u z + ρ' z.1 1 • u z :=
          constantStripCRDefect_longitudinalCutoff (hu.differentiable (by norm_num)) hρd z
        rw [hp, show constantStripCRDefect J u z = 0 from hz0, smul_zero,
          zero_add, norm_smul]
        have hnorm : ‖ρ' z.1 1‖ ≤ M * R⁻¹ := by
          refine ((ρ' z.1).le_opNorm 1).trans ?_
          simpa using hρbound z.1
        exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      calc ‖b‖ ≤ ‖A x‖ := hbA
        _ ≤ C * ‖D x‖ := hbound x
        _ ≤ C * ((M * R⁻¹) * ‖uLp‖) := mul_le_mul_of_nonneg_left hDnorm hC.le
        _ = K / R := by dsimp [K]; rw [div_eq_mul_inv]; ring
    have hbzero : b = 0 := by
      by_contra hb
      have hB : 0 < ‖b‖ := norm_pos_iff.mpr hb
      let R := 1 + (L : ℝ) + K / ‖b‖
      have hR : 0 < R := by dsimp [R]; positivity
      have hLR : (L : ℝ) ≤ R := by dsimp [R]; linarith [div_nonneg hK hB.le]
      have h := (le_div_iff₀ hR).mp (hEstimate R hR hLR)
      have hprod : ‖b‖ * (K / ‖b‖) = K := by field_simp
      dsimp [R] at h
      rw [mul_add, hprod, mul_add, mul_one] at h
      nlinarith [mul_nonneg hB.le (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hAE : S.indicator u =ᵐ[stripMeasure] (0 : Point → V) := by
      have hB : b =ᵐ[stripMeasure] S.indicator u := hSLp.coeFn_toLp
      rw [hbzero] at hB
      exact hB.symm.trans (Lp.coeFn_zero V 4 stripMeasure)
    filter_upwards [hAE] with z hz hzS
    have hzS' : z ∈ S := hzS
    simpa only [indicator_of_mem hzS', Pi.zero_apply] using hz
  filter_upwards [ae_all_iff.2 hwindow] with z hz
  obtain ⟨n, hn⟩ := exists_nat_ge |z.1|
  exact hz n hn

end JainFirst.Native.Slice.Block
