module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Strip
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# An exponent-four value estimate for transverse constant strip ends

Apply the isotropic strip energy identity to the boundary-preserving radial
rescaling `u ↦ sqrt (ε² + ‖u‖²) • u`. The extra squared terms in its two derivative
slots control the cost of differentiating the radial factor in the CR defect.
This gives an `L⁴` value estimate from transverse Poincaré and Hölder.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
local notation "μ" => TauCeti.StripSobolev.stripMeasure

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {form : SymplecticForm V} {J : AlmostComplexStructure V}

private def radialRadius (ε : ℝ) (x : V) : ℝ := Real.sqrt (ε ^ 2 + ‖x‖ ^ 2)

omit [InnerProductSpace ℝ V] in
private theorem radialRadius_sq (ε : ℝ) (x : V) :
    radialRadius ε x ^ 2 = ε ^ 2 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ V] in
private theorem radialRadius_pos {ε : ℝ} (hε : 0 < ε) (x : V) : 0 < radialRadius ε x :=
  Real.sqrt_pos.2 (by positivity)

omit [InnerProductSpace ℝ V] in
private theorem norm_le_radialRadius (ε : ℝ) (x : V) : ‖x‖ ≤ radialRadius ε x := by
  have hr : 0 ≤ radialRadius ε x := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) hr).1
  rw [radialRadius_sq]
  linarith [sq_nonneg ε]

private def radialD (ε : ℝ) (x a : V) : V :=
  radialRadius ε x • a + (⟪x, a⟫ / radialRadius ε x) • x

private theorem norm_sq_smul_add_smul (a b : V) (r s : ℝ) :
    ‖r • a + s • b‖ ^ 2 = r ^ 2 * ‖a‖ ^ 2 + 2 * r * s * ⟪a, b⟫ + s ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  ring

omit [InnerProductSpace ℝ V] in
private theorem norm_sum_sq_le (a b : V) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := (sq_le_sq₀ (norm_nonneg (a + b)) (add_nonneg (norm_nonneg a) (norm_nonneg b))).2
    (norm_add_le a b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem inner_self_J_eq_zero (hg : ∀ v w, form v (J w) = ⟪v, w⟫) (x : V) :
    ⟪x, J x⟫ = 0 := by
  rw [← hg, AlmostComplexStructure.apply_apply]
  simp

private theorem radialD_norm_sq_le {ε : ℝ} (hε : 0 < ε) (x a : V) :
    ‖radialD ε x a‖ ^ 2 ≤ 4 * (radialRadius ε x ^ 2 * ‖a‖ ^ 2) := by
  have hr := radialRadius_pos hε x
  have hc : |⟪x, a⟫ / radialRadius ε x| ≤ ‖a‖ := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    calc
      |⟪x, a⟫| ≤ ‖x‖ * ‖a‖ := abs_real_inner_le_norm _ _
      _ ≤ radialRadius ε x * ‖a‖ := mul_le_mul_of_nonneg_right
        (norm_le_radialRadius ε x) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hb : ‖radialD ε x a‖ ≤ 2 * (radialRadius ε x * ‖a‖) := by
    unfold radialD
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hd := mul_le_mul hc (norm_le_radialRadius ε x) (norm_nonneg _) (norm_nonneg _)
    linarith [mul_comm ‖a‖ (radialRadius ε x)]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hb
  nlinarith

private theorem radialD_energy {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫) (x a b : V) :
    radialRadius ε x ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + ‖radialD ε x a + J (radialD ε x b)‖ ^ 2 ≤
      (‖radialD ε x a‖ ^ 2 + ‖radialD ε x b‖ ^ 2) +
        2 * (radialRadius ε x ^ 2 * ‖a + J b‖ ^ 2) := by
  let r := radialRadius ε x
  let cs := ⟪x, a⟫ / r
  let ct := ⟪x, b⟫ / r
  let e := cs • x + ct • J x
  have hr : 0 < r := radialRadius_pos hε x
  have hx : ‖x‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr.le).2 (norm_le_radialRadius ε x)
  have hs : ⟪a, x⟫ = r * cs := by
    rw [real_inner_comm x a]
    exact (mul_div_cancel₀ _ hr.ne').symm
  have ht : ⟪b, x⟫ = r * ct := by
    rw [real_inner_comm x b]
    exact (mul_div_cancel₀ _ hr.ne').symm
  have hJx : ‖J x‖ = ‖x‖ :=
    SymplecticForm.norm_apply_eq_norm_of_apply_apply_self_eq_inner (fun v ↦ hg v v) x
  have he : ‖e‖ ^ 2 = (cs ^ 2 + ct ^ 2) * ‖x‖ ^ 2 := by
    rw [show e = cs • x + ct • J x from rfl, norm_sq_smul_add_smul,
      inner_self_J_eq_zero hg, hJx]
    ring
  have hgrad : r ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 2 * ‖e‖ ^ 2 ≤
      ‖radialD ε x a‖ ^ 2 + ‖radialD ε x b‖ ^ 2 := by
    change _ ≤ ‖r • a + cs • x‖ ^ 2 + ‖r • b + ct • x‖ ^ 2
    rw [he, norm_sq_smul_add_smul, norm_sq_smul_add_smul, hs, ht]
    have hn : 0 ≤ (2 * r ^ 2 - ‖x‖ ^ 2) * (cs ^ 2 + ct ^ 2) :=
      mul_nonneg (by linarith [sq_nonneg r]) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  have hsum : radialD ε x a + J (radialD ε x b) = r • (a + J b) + e := by
    change (r • a + cs • x) + J.toLinearMap (r • b + ct • x) =
      r • (a + J.toLinearMap b) + (cs • x + ct • J.toLinearMap x)
    rw [map_add, map_smul, map_smul, smul_add]
    abel
  have hD : ‖radialD ε x a + J (radialD ε x b)‖ ^ 2 ≤
      2 * (r ^ 2 * ‖a + J b‖ ^ 2) + 2 * ‖e‖ ^ 2 := by
    rw [hsum]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, mul_add] using
      (norm_sum_sq_le (r • (a + J b)) e)
  linarith

private def radialSection (ε : ℝ) (u : Point → V) (z : Point) : V :=
  radialRadius ε (u z) • u z

private theorem contDiff_radialSection {ε : ℝ} (hε : 0 < ε) {u : Point → V}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (radialSection ε u) := by
  apply ContDiff.smul ?_ hu
  apply (ContDiff.add contDiff_const (hu.norm_sq ℝ)).sqrt
  intro z
  positivity

private theorem fderiv_radialSection {ε : ℝ} (hε : 0 < ε) {u : Point → V}
    (hu : DifferentiableAt ℝ u z) (v : Point) :
    fderiv ℝ (radialSection ε u) z v = radialD ε (u z) (fderiv ℝ u z v) := by
  have hr := radialRadius_pos hε (u z)
  have h := ((hu.hasFDerivAt.norm_sq).const_add (ε ^ 2)).sqrt (by positivity)
  rw [show fderiv ℝ (radialSection ε u) z = _ from (h.smul hu.hasFDerivAt).fderiv]
  simp only [radialD, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  rw [show Real.sqrt (ε ^ 2 + ‖u z‖ ^ 2) = radialRadius ε (u z) from rfl]
  congr 1
  apply congrArg (fun a : ℝ ↦ a • u z)
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private def derivativeEnergy (u : Point → V) (z : Point) : ℝ :=
  ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ u z stdComplexLineImag‖ ^ 2

private theorem continuous_derivativeEnergy {u : Point → V} (hu : ContDiff ℝ 2 u) :
    Continuous (derivativeEnergy u) := by
  have hdu := hu.continuous_fderiv (by norm_num)
  exact ((hdu.clm_apply continuous_const).norm.pow 2).add
    ((hdu.clm_apply continuous_const).norm.pow 2)

private theorem hasCompactSupport_derivativeEnergy {u : Point → V} (hc : HasCompactSupport u) :
    HasCompactSupport (derivativeEnergy u) := by
  exact ((hc.fderiv_apply ℝ stdComplexLineReal).comp_left
    (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)).add
    ((hc.fderiv_apply ℝ stdComplexLineImag).comp_left
      (g := fun x : V ↦ ‖x‖ ^ 2) (by simp))

/-- The constant strip Cauchy--Riemann defect in ordinary strip coordinates. -/
def constantStripCRDefect (J : AlmostComplexStructure V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ u z stdComplexLineReal + J (fderiv ℝ u z stdComplexLineImag)

variable [FiniteDimensional ℝ V]

private theorem continuous_constantStripCRDefect {u : Point → V} (hu : ContDiff ℝ 2 u) :
    Continuous (constantStripCRDefect J u) := by
  have hdu := hu.continuous_fderiv (by norm_num)
  exact (hdu.clm_apply continuous_const).add
    (J.toLinearMap.toContinuousLinearMap.continuous.comp (hdu.clm_apply continuous_const))

omit [FiniteDimensional ℝ V] in
private theorem hasCompactSupport_constantStripCRDefect {u : Point → V} (hc : HasCompactSupport u) :
    HasCompactSupport (constantStripCRDefect J u) :=
  (hc.fderiv_apply ℝ stdComplexLineReal).add
    ((hc.fderiv_apply ℝ stdComplexLineImag).comp_left (g := J.toLinearMap) (map_zero _))

private theorem radialSection_value_sq_le {L₀ L₁ : Submodule ℝ V}
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫) (hL₀ : form.IsIsotropic L₀) (hL₁ : form.IsIsotropic L₁)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ w : Point → V, ContDiff ℝ 2 w → HasCompactSupport w →
      (∀ s, w (s, 0) ∈ L₀) → (∀ s, w (s, 1) ∈ L₁) →
      (∫ z, ‖w z‖ ^ 2 + derivativeEnergy w z ∂μ) ≤
        C * ∫ z, ‖constantStripCRDefect J w z‖ ^ 2 ∂μ)
    {u : Point → V} (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (h₀ : ∀ s, u (s, 0) ∈ L₀) (h₁ : ∀ s, u (s, 1) ∈ L₁) {ε : ℝ} (hε : 0 < ε) :
    (∫ z, ‖radialSection ε u z‖ ^ 2 ∂μ) ≤
      (8 * C) * ∫ z, radialRadius ε (u z) ^ 2 * ‖constantStripCRDefect J u z‖ ^ 2 ∂μ := by
  let w := radialSection ε u
  let A := fun z ↦ radialRadius ε (u z) ^ 2 * derivativeEnergy u z
  let B := fun z ↦ radialRadius ε (u z) ^ 2 * ‖constantStripCRDefect J u z‖ ^ 2
  have hw : ContDiff ℝ 2 w := contDiff_radialSection hε hu
  have hcw : HasCompactSupport w := hc.smul_left
  have hw₀ (s : ℝ) : w (s, 0) ∈ L₀ := L₀.smul_mem _ (h₀ s)
  have hw₁ (s : ℝ) : w (s, 1) ∈ L₁ := L₁.smul_mem _ (h₁ s)
  have hR : Continuous (fun z ↦ radialRadius ε (u z) ^ 2) := by
    simp only [radialRadius_sq]
    fun_prop
  have hAi : Integrable A μ :=
    ((hR.mul (continuous_derivativeEnergy hu)).integrable_of_hasCompactSupport
      (hasCompactSupport_derivativeEnergy hc).mul_left).integrableOn
  have hBi : Integrable B μ :=
    ((hR.mul ((continuous_constantStripCRDefect (J := J) hu).norm.pow 2)).integrable_of_hasCompactSupport
      ((hasCompactSupport_constantStripCRDefect (J := J) hc).comp_left
        (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)).mul_left).integrableOn
  have hGi : Integrable (derivativeEnergy w) μ :=
    ((continuous_derivativeEnergy hw).integrable_of_hasCompactSupport
      (hasCompactSupport_derivativeEnergy hcw)).integrableOn
  have hDws : HasCompactSupport (fun z ↦ ‖constantStripCRDefect J w z‖ ^ 2) :=
    (hasCompactSupport_constantStripCRDefect hcw).comp_left (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)
  have hDi : Integrable (fun z ↦ ‖constantStripCRDefect J w z‖ ^ 2) μ :=
    (((continuous_constantStripCRDefect hw).norm.pow 2).integrable_of_hasCompactSupport hDws).integrableOn
  have hWs : HasCompactSupport (fun z ↦ ‖w z‖ ^ 2) :=
    hcw.comp_left (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)
  have hVi : Integrable (fun z ↦ ‖w z‖ ^ 2) μ :=
    ((hw.continuous.norm.pow 2).integrable_of_hasCompactSupport hWs).integrableOn
  have hE : (∫ z, derivativeEnergy w z ∂μ) = (∫ z, ‖constantStripCRDefect J w z‖ ^ 2 ∂μ) :=
    integral_norm_partialDeriv_sq_strip_eq_integral_norm_cauchyRiemann_sq hg hw hcw hL₀ hL₁ hw₀ hw₁
  have hpoint (z : Point) : A z + ‖constantStripCRDefect J w z‖ ^ 2 ≤
      derivativeEnergy w z + 2 * B z := by
    have hd := hu.differentiable (by norm_num) z
    simpa only [A, B, w, derivativeEnergy, constantStripCRDefect, fderiv_radialSection hε hd] using
      radialD_energy hε hg (u z) (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)
  have hAB : (∫ z, A z ∂μ) ≤ 2 * ∫ z, B z ∂μ := by
    have h := integral_mono (hAi.add hDi) (hGi.add (hBi.const_mul 2)) hpoint
    simp only [Pi.add_apply] at h
    rw [integral_add hAi hDi, integral_add hGi (hBi.const_mul 2), integral_const_mul, hE] at h
    linarith
  have hAG : (∫ z, derivativeEnergy w z ∂μ) ≤ 4 * ∫ z, A z ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hGi (hAi.const_mul 4)
    intro z
    have hd := hu.differentiable (by norm_num) z
    have hs := radialD_norm_sq_le hε (u z) (fderiv ℝ u z stdComplexLineReal)
    have ht := radialD_norm_sq_le hε (u z) (fderiv ℝ u z stdComplexLineImag)
    simp only [derivativeEnergy, A, w, fderiv_radialSection hε hd]
    linarith only [hs, ht]
  have hv := hP w hw hcw hw₀ hw₁
  rw [integral_add hVi hGi, ← hE] at hv
  have hG₀ : 0 ≤ ∫ z, derivativeEnergy w z ∂μ := integral_nonneg (fun _ ↦ by
    unfold derivativeEnergy
    positivity)
  calc (∫ z, ‖w z‖ ^ 2 ∂μ) ≤ C * ∫ z, derivativeEnergy w z ∂μ := by linarith
    _ ≤ C * (4 * (2 * ∫ z, B z ∂μ)) :=
      mul_le_mul_of_nonneg_left (hAG.trans (mul_le_mul_of_nonneg_left hAB (by norm_num))) hC
    _ = _ := by ring

/-- A global (L^4) value estimate for a transverse constant strip end in its
compatible inner-product norm. The sections here are globally (C^2), with
compact support and the specified linear isotropic boundary values. -/
theorem exists_integral_norm_four_le_mul_constantStripCRDefect_four
    {L₀ L₁ : Submodule ℝ V} (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (hL₀ : form.IsIsotropic L₀) (hL₁ : form.IsIsotropic L₁) (htrans : Disjoint L₀ L₁) :
    ∃ C > (0 : ℝ), ∀ u : ℝ × ℝ → V, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ s, u (s, 0) ∈ L₀) → (∀ s, u (s, 1) ∈ L₁) →
      (∫ z, ‖u z‖ ^ 4 ∂TauCeti.StripSobolev.stripMeasure) ≤
        C * ∫ z, ‖constantStripCRDefect J u z‖ ^ 4 ∂TauCeti.StripSobolev.stripMeasure := by
  obtain ⟨C, hC, hP⟩ := exists_integral_norm_sq_add_partialDeriv_sq_strip_le_mul hg hL₀ hL₁ htrans
  refine ⟨(8 * C) ^ 2, by positivity, fun u hu hc h₀ h₁ ↦ ?_⟩
  let D := constantStripCRDefect J u
  let X := ∫ z, ‖u z‖ ^ 4 ∂μ
  let Y := ∫ z, ‖D z‖ ^ 4 ∂μ
  let Z := ∫ z, ‖u z‖ ^ 2 * ‖D z‖ ^ 2 ∂μ
  let E := ∫ z, ‖D z‖ ^ 2 ∂μ
  have hDc : Continuous D := continuous_constantStripCRDefect hu
  have hDs : HasCompactSupport D := hasCompactSupport_constantStripCRDefect hc
  have hUsq : HasCompactSupport (fun z ↦ ‖u z‖ ^ 2) := hc.comp_left (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)
  have hDsq : HasCompactSupport (fun z ↦ ‖D z‖ ^ 2) := hDs.comp_left (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)
  have hEi : Integrable (fun z ↦ ‖D z‖ ^ 2) μ :=
    ((hDc.norm.pow 2).integrable_of_hasCompactSupport hDsq).integrableOn
  have hZi : Integrable (fun z ↦ ‖u z‖ ^ 2 * ‖D z‖ ^ 2) μ :=
    (((hu.continuous.norm.pow 2).mul (hDc.norm.pow 2)).integrable_of_hasCompactSupport
      hDsq.mul_left).integrableOn
  have hX : X ≤ (8 * C) * Z := by
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    have hE₀ : 0 ≤ E := integral_nonneg (fun _ ↦ sq_nonneg _)
    let ε := min 1 (γ / ((8 * C) * E + 1))
    have hε : 0 < ε := lt_min zero_lt_one (div_pos hγ (by positivity))
    have hε₁ : ε ≤ 1 := min_le_left _ _
    have hεlimit : ε * ((8 * C) * E + 1) ≤ γ :=
      (le_div_iff₀ (by positivity : 0 < (8 * C) * E + 1)).1 (min_le_right _ _)
    have herr : (8 * C) * (ε ^ 2 * E) ≤ γ := by
      have heps := mul_le_mul_of_nonneg_left hε₁ hε.le
      have hm := mul_le_mul_of_nonneg_right heps (show 0 ≤ (8 * C) * E by positivity)
      nlinarith only [hm, hεlimit, hε.le]
    have hV := radialSection_value_sq_le hg hL₀ hL₁ hC.le hP hu hc h₀ h₁ hε
    have hcR : HasCompactSupport (radialSection ε u) := hc.smul_left
    have hRs : HasCompactSupport (fun z ↦ ‖radialSection ε u z‖ ^ 2) :=
      hcR.comp_left (g := fun x : V ↦ ‖x‖ ^ 2) (by simp)
    have hRint : Integrable (fun z ↦ ‖radialSection ε u z‖ ^ 2) μ :=
      (((contDiff_radialSection hε hu).continuous.norm.pow 2).integrable_of_hasCompactSupport hRs).integrableOn
    have hUfour : HasCompactSupport (fun z ↦ ‖u z‖ ^ 4) :=
      hc.comp_left (g := fun x : V ↦ ‖x‖ ^ 4) (by simp)
    have hXint : Integrable (fun z ↦ ‖u z‖ ^ 4) μ :=
      ((hu.continuous.norm.pow 4).integrable_of_hasCompactSupport hUfour).integrableOn
    have hXR : X ≤ ∫ z, ‖radialSection ε u z‖ ^ 2 ∂μ := by
      refine integral_mono hXint hRint (fun z ↦ ?_)
      rw [radialSection, norm_smul, Real.norm_eq_abs, abs_of_pos (radialRadius_pos hε (u z)),
        mul_pow, radialRadius_sq]
      nlinarith only [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖u z‖)]
    have hB : (∫ z, radialRadius ε (u z) ^ 2 * ‖D z‖ ^ 2 ∂μ) = ε ^ 2 * E + Z := by
      simp only [radialRadius_sq, add_mul]
      rw [integral_add (hEi.const_mul _) hZi, integral_const_mul]
    change (∫ z, ‖radialSection ε u z‖ ^ 2 ∂μ) ≤
      (8 * C) * ∫ z, radialRadius ε (u z) ^ 2 * ‖D z‖ ^ 2 ∂μ at hV
    rw [hB] at hV
    linarith only [hXR, hV, herr]
  have hX₀ : 0 ≤ X := integral_nonneg (fun _ ↦ by positivity)
  have hY₀ : 0 ≤ Y := integral_nonneg (fun _ ↦ by positivity)
  have hZ₀ : 0 ≤ Z := integral_nonneg (fun _ ↦ by positivity)
  have hXY : Z ^ 2 ≤ X * Y := by
    have hu2 : MemLp (fun z ↦ ‖u z‖ ^ 2) (ENNReal.ofReal 2) μ :=
      (hu.continuous.norm.pow 2).memLp_of_hasCompactSupport hUsq
    have hd2 : MemLp (fun z ↦ ‖D z‖ ^ 2) (ENNReal.ofReal 2) μ :=
      (hDc.norm.pow 2).memLp_of_hasCompactSupport hDsq
    have hZroot : Z ≤ √X * √Y := by
      simpa only [Z, X, Y, Real.rpow_two, ← pow_mul, show 2 * 2 = (4 : ℕ) by norm_num,
        ← Real.sqrt_eq_rpow] using integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ ↦ sq_nonneg _) hu2 hd2
    calc Z ^ 2 ≤ (√X * √Y) ^ 2 := (sq_le_sq₀ hZ₀ (by positivity)).2 hZroot
      _ = X * Y := by rw [mul_pow, Real.sq_sqrt hX₀, Real.sq_sqrt hY₀]
  change X ≤ (8 * C) ^ 2 * Y
  rcases hX₀.eq_or_lt with h | h
  · rw [← h]
    positivity
  · apply (mul_le_mul_iff_right₀ h).mp
    calc X * X = X ^ 2 := (sq X).symm
      _ ≤ ((8 * C) * Z) ^ 2 := (sq_le_sq₀ hX₀ (by positivity)).2 hX
      _ ≤ (8 * C) ^ 2 * (X * Y) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hXY (sq_nonneg _)
      _ = X * ((8 * C) ^ 2 * Y) := by ring

end JainFirst.Native.Slice.Block
