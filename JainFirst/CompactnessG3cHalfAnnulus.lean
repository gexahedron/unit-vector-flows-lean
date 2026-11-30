/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license.
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import TauCeti.Geometry.Symplectic.Area.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Disc
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Topology.MetricSpace.Annulus
import TauCeti.Geometry.Symplectic.Liouville.Linear

/-!
# Stokes and radial integration on upper half-annuli

The polar-coordinate Stokes formula applies to one-forms continuous up to the
diameter and differentiable in the interior. For a symplectic pullback with
isotropic boundary values, the diameter integrals vanish. The same polar
coordinates differentiate the integral of a density over an expanding
half-disc, even when the density is singular at the centre.

The proofs adapt the corresponding results from newer Tau Ceti to the project pin.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Interval
open scoped Real Topology

namespace JainFirst

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem circleMap_im (c : ℂ) (r θ : ℝ) :
    (circleMap c r θ).im = c.im + r * Real.sin θ := by
  simp [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, add_comm]

/-- For `r > 0` and `θ ∈ (-π, π]`, the point at angle `θ` of the circle of radius `r` about `z₀`
lies in the closed upper half-plane `z₀.im ≤ z.im` exactly when `θ ∈ [0, π]`. -/
private theorem im_le_circleMap_im_iff {z₀ : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    z₀.im ≤ (circleMap z₀ r θ).im ↔ θ ∈ Icc 0 π := by
  rw [circleMap_im, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left hr]
  refine ⟨fun h ↦ ⟨not_lt.1 fun hneg ↦ ?_, hθ.2⟩, fun h ↦
    Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2⟩
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ.1).not_ge h

/-- The closed upper half `{z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}` of the annulus of
radii `a` and `b` about `z₀` is closed. -/
private theorem isClosed_upperHalfAnnulus (z₀ : ℂ) (a b : ℝ) :
    IsClosed {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  have hn : Continuous (fun z : ℂ ↦ ‖z - z₀‖) := by fun_prop
  exact (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))

/-- For `θ ∈ [0, π]`, the point at angle `θ` of a circle of radius `r ∈ [a, b]` about `z₀`, with
`0 ≤ a`, lies in the closed upper half of the annulus `a ≤ |z - z₀| ≤ b`. -/
private theorem circleMap_mem_upperHalfAnnulus {z₀ : ℂ} {a b r θ : ℝ} (ha : 0 ≤ a)
    (hr : r ∈ Icc a b)
    (hθ : θ ∈ Icc 0 π) :
    circleMap z₀ r θ ∈ {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  refine ⟨?_, circleMap_mem_setOf_le_norm_sub_le ha hr θ⟩
  rw [circleMap_im, le_add_iff_nonneg_right]
  exact mul_nonneg (ha.trans hr.1) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

/-- A polar point of the rectangle `[a, b] × [0, π]`, with `0 ≤ a`, maps into the closed upper
half of the annulus. -/
private theorem add_polarCoord_symm_mem_upperHalfAnnulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ Icc (a, 0) (b, π)) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
  rw [add_polarCoord_symm_eq_circleMap]
  exact circleMap_mem_upperHalfAnnulus ha ⟨hp.1.1, hp.2.1⟩ ⟨hp.1.2, hp.2.2⟩

/-- A polar point of the open rectangle `(a, b) × (0, π)`, with `0 ≤ a`, maps into the open
upper half-annulus of radii `a` and `b` about `z₀`. -/
private theorem add_polarCoord_symm_mem_openUpperHalfAnnulus (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {p : ℝ × ℝ} (hp : p ∈ Ioo a b ×ˢ Ioo 0 π) :
    z₀ + Complex.polarCoord.symm p ∈ {z : ℂ | z₀.im < z.im ∧ a < ‖z - z₀‖ ∧ ‖z - z₀‖ < b} := by
  obtain ⟨⟨hr₁, hr₂⟩, hθ₁, hθ₂⟩ := hp
  have hr : 0 < p.1 := ha.trans_lt hr₁
  rw [mem_ofPred_eq, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos hr,
    add_polarCoord_symm_eq_circleMap, circleMap_im, lt_add_iff_pos_right]
  exact ⟨mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ₁ hθ₂), hr₁, hr₂⟩

/-- Polar integration over a region `S` whose polar points in the slit-plane chart are exactly
those of `[a, b] × T`, for an angular set `T` that agrees almost everywhere with its part in
`(-π, π)`. -/
private theorem integral_comp_polarCoord_symm_prod (f : ℂ → F) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a)
    {T : Set ℝ} (hT : MeasurableSet T) (hTae : Ioo (-π) π ∩ T =ᵐ[volume] T) {S : Set ℂ}
    (hS : MeasurableSet S)
    (hST : ∀ r θ, 0 < r → θ ∈ Ioo (-π) π →
      (z₀ + Complex.polarCoord.symm (r, θ) ∈ S ↔ r ∈ Icc a b ∧ θ ∈ T)) :
    (∫ p in Icc a b ×ˢ T, p.1 • f (z₀ + Complex.polarCoord.symm p)) = ∫ z in S, f z := by
  rw [← integral_indicator hS, ← integral_add_left_eq_self (S.indicator f) z₀,
    ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦ p.1 • S.indicator f (z₀ + Complex.polarCoord.symm p))
      ((Icc a b ×ˢ T).indicator (fun p : ℝ × ℝ ↦ p.1 • f (z₀ + Complex.polarCoord.symm p)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp only
    by_cases h : z₀ + Complex.polarCoord.symm (r, θ) ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hST r θ hr hθ).1 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hST r θ hr hθ).2 h), smul_zero]
  rw [setIntegral_congr_fun (by simp [_root_.polarCoord_target]; measurability) hEq,
    setIntegral_indicator (measurableSet_Icc.prod hT)]
  have he : _root_.polarCoord.target ∩ (Icc a b ×ˢ T) =
      (Ioi 0 ∩ Icc a b) ×ˢ (Ioo (-π) π ∩ T) := by
    ext ⟨r, θ⟩
    simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod]
    tauto
  have hrad : Ioi (0 : ℝ) ∩ Icc a b =ᵐ[volume] Icc a b :=
    (Ioi_ae_eq_Ici.inter .rfl).trans
      (inter_eq_right.mpr (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha))).eventuallyEqSet
  rw [he, Measure.volume_eq_prod]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq hrad hTae).symm

/-- Polar integration over the closed upper half of the annulus of radii `a` and `b` about `z₀`,
with radial Jacobian `p.1`, including the half-disc case `a = 0`. The angular interval `[0, π]`
includes both endpoints, whose contribution is null. -/
private theorem integral_comp_polarCoord_symm_Icc_zero_pi (f : ℂ → F) (z₀ : ℂ) {a b : ℝ}
    (ha : 0 ≤ a) :
    (∫ p in Icc (a, 0) (b, π), p.1 • f (z₀ + Complex.polarCoord.symm p)) =
      ∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z := by
  have hS : MeasurableSet {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    (isClosed_upperHalfAnnulus z₀ a b).measurableSet
  have hang : Ioo (-π) π ∩ Icc 0 π =ᵐ[volume] Icc (0 : ℝ) π := by
    have : Ioo (-π) π ∩ Icc 0 π = Ico 0 π := by
      ext θ
      simp only [mem_inter_iff, mem_Ioo, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨⟨_, h⟩, h0, _⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨⟨by linarith [Real.pi_pos], h⟩, h0, h.le⟩
    rw [this]
    exact Ico_ae_eq_Icc
  rw [Icc_prod_eq]
  refine integral_comp_polarCoord_symm_prod f z₀ ha measurableSet_Icc hang hS
    fun r θ hr hθ ↦ ?_
  have him : z₀.im ≤ (z₀ + Complex.polarCoord.symm (r, θ)).im ↔ θ ∈ Icc 0 π := by
    rw [TauCeti.add_polarCoord_symm_eq_circleMap]
    exact im_le_circleMap_im_iff hr (Ioo_subset_Ioc_self hθ)
  simp only [mem_ofPred_eq, him, add_sub_cancel_left, Complex.norm_polarCoord_symm,
    abs_of_pos hr, mem_Icc]
  tauto


private theorem integral_upperHalfAnnulus_eq_integral_circleMap {f : ℂ → F} {z₀ : ℂ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ContinuousOn f {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
    (∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, f z) =
      ∫ r in a..b, r • ∫ θ in 0..π, f (circleMap z₀ r θ) := by
  have hP : Continuous fun p : ℝ × ℝ ↦ circleMap z₀ p.1 p.2 := by
    simp only [circleMap]
    fun_prop
  have hmem (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 π) :
      circleMap z₀ p.1 p.2 ∈ {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} :=
    circleMap_mem_upperHalfAnnulus ha hp.1 hp.2
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (circleMap z₀ p.1 p.2))
      (Icc a b ×ˢ Icc 0 π) :=
    (continuous_fst.continuousOn.smul (hf.comp hP.continuousOn hmem)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [← integral_comp_polarCoord_symm_Icc_zero_pi f z₀ ha, Icc_prod_eq,
    Measure.volume_eq_prod]
  simp_rw [add_polarCoord_symm_eq_circleMap]
  rw [setIntegral_prod _ hint]
  simp_rw [integral_smul, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Stokes' formula on a rectangle for a form differentiable in its interior. -/
private theorem integral_prod_Icc_eq_of_extDeriv_eq
    {ω : (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F} {dω : ℝ × ℝ → F} {a b : ℝ × ℝ} (hab : a ≤ b)
    (hc : ContinuousOn ω (Icc a b))
    (hd : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2,
      DifferentiableAt ℝ ω z ∧ extDeriv ω z ![(1, 0), (0, 1)] = dω z)
    (hi : IntegrableOn dω (Icc a b)) :
    (∫ z in Icc a b, dω z) =
      ((∫ t in a.2..b.2, ω (b.1, t) (fun _ ↦ (0, 1))) -
        ∫ t in a.2..b.2, ω (a.1, t) (fun _ ↦ (0, 1))) -
      ((∫ s in a.1..b.1, ω (s, b.2) (fun _ ↦ (1, 0))) -
        ∫ s in a.1..b.1, ω (s, a.2) (fun _ ↦ (1, 0))) := by
  let f := fun z ↦ ω z (fun _ ↦ (0, 1))
  let g := fun z ↦ -ω z (fun _ ↦ (1, 0))
  set U : Set (ℝ × ℝ) := Ioo a.1 b.1 ×ˢ Ioo a.2 b.2
  have hU : MeasurableSet U := measurableSet_Ioo.prod measurableSet_Ioo
  have hf z (hz : z ∈ U) := (hd z hz).1.hasFDerivAt.continuousAlternatingMap_apply_const
    (fun _ ↦ ((0, 1) : ℝ × ℝ))
  have hg z (hz : z ∈ U) : HasFDerivAt g
      (-(fderiv ℝ ω z).flipAlternating fun _ ↦ ((1, 0) : ℝ × ℝ)) z :=
    ((hd z hz).1.hasFDerivAt.continuousAlternatingMap_apply_const
      (fun _ ↦ ((1, 0) : ℝ × ℝ))).neg
  have hcurl z (hz : z ∈ U) :
      fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = dω z := by
    rw [← (hd z hz).2]
    simp [f, g, extDeriv_apply_pair_of_differentiableAt (hd z hz).1, sub_eq_add_neg]
  -- The boundary of the rectangle is null, so only the interior matters.
  have hIoo : U =ᵐ[volume] Icc a b := by
    rw [Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hi' : IntegrableOn (fun z ↦ fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) (Icc a b) :=
    (((hi.congr_set_ae hIoo).congr_fun (fun z hz ↦ (hcurl z hz).symm) hU)).congr_set_ae
      hIoo.symm
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g) a b
    hab ((ContinuousAlternatingMap.apply ℝ _ F _).continuous.comp_continuousOn hc)
    ((ContinuousAlternatingMap.apply ℝ _ F _).continuous.comp_continuousOn hc).neg
    (fun z hz ↦ (hf z hz).differentiableAt.hasFDerivAt)
    (fun z hz ↦ (hg z hz).differentiableAt.hasFDerivAt) hi'
  rw [setIntegral_congr_set hIoo.symm, setIntegral_congr_fun hU hcurl,
    setIntegral_congr_set hIoo] at h
  simp only [f, g, intervalIntegral.integral_neg] at h
  rw [h]
  abel

private def polarPullback (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) :
    ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F :=
  fun p ↦ (ω (z₀ + Complex.polarCoord.symm p)).compContinuousLinearMap
    (fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) p)

/-- The polar pullback on the radial vector is the form on the unit radial vector `e^{iθ}`. -/
private theorem polarPullback_apply_radial (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) (r θ : ℝ) :
    polarPullback ω z₀ (r, θ) (fun _ ↦ (1, 0)) = ω (circleMap z₀ r θ) (fun _ ↦ exp (θ * I)) := by
  have hd : fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) (r, θ) (1, 0) = exp (θ * I) := by
    simp only [(hasFDerivAt_add_polarCoord_symm (r, θ) z₀).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, equivRealProd_symm_fderivPolarCoordSymm_apply_one_zero]
  simp only [polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hd]
  rw [add_polarCoord_symm_eq_circleMap]

/-- The polar pullback on the angular vector is the form on the circle velocity. -/
private theorem polarPullback_apply_angular (ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F) (z₀ : ℂ) (r θ : ℝ) :
    polarPullback ω z₀ (r, θ) (fun _ ↦ (0, 1)) =
      ω (circleMap z₀ r θ) (fun _ ↦ circleMap 0 r θ * I) := by
  have hd : fderiv ℝ (fun q ↦ z₀ + Complex.polarCoord.symm q) (r, θ) (0, 1) =
      circleMap 0 r θ * I := by
    simp only [(hasFDerivAt_add_polarCoord_symm (r, θ) z₀).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, equivRealProd_symm_fderivPolarCoordSymm_apply_zero_one]
  simp only [polarPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, hd]
  rw [add_polarCoord_symm_eq_circleMap]

/-- Stokes' formula on a closed upper half-annulus. Let `S` be the closed upper half
`{z | z₀.im ≤ z.im}` of the annulus of radii `0 ≤ a ≤ b` about `z₀`. If a one-form `ω` is continuous
on `S` and differentiable at its interior points, where its exterior derivative on `(1, I)` agrees
with a function `dω` continuous on `S`, then the integral of `dω` over `S` is the integral of `ω`
over the positively oriented boundary of `S`: the outer half-circle minus the inner half-circle,
both traversed from the angle `0` to `π`, plus the two segments of the diameter, both traversed
towards increasing real part. -/
theorem integral_upperHalfAnnulus_eq_of_extDeriv_eq {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] F} {dω : ℂ → F}
    (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hω : ContinuousOn ω {z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b})
    (hdω : ContinuousOn dω {z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b})
    (hd : ∀ z, z₀.im < z.im → a < ‖z - z₀‖ → ‖z - z₀‖ < b →
      DifferentiableAt ℝ ω z ∧ extDeriv ω z ![1, I] = dω z) :
    ∫ z in {z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, dω z =
      (∫ θ in 0..π, ω (circleMap z₀ b θ) (fun _ ↦ circleMap 0 b θ * I)) -
        (∫ θ in 0..π, ω (circleMap z₀ a θ) (fun _ ↦ circleMap 0 a θ * I)) +
        (∫ r in a..b, ω (z₀ + r) (fun _ ↦ 1)) + ∫ r in a..b, ω (z₀ - r) (fun _ ↦ 1) := by
  set S : Set ℂ := {z | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  set P : ℝ × ℝ → ℂ := fun p ↦ z₀ + Complex.polarCoord.symm p
  set U : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo 0 π
  have hP : ContDiff ℝ 2 P := contDiff_add_polarCoord_symm z₀
  have hmem (p : ℝ × ℝ) (hp : p ∈ Icc (a, 0) (b, π)) : P p ∈ S :=
    add_polarCoord_symm_mem_upperHalfAnnulus z₀ ha hp
  have hmemU (p : ℝ × ℝ) (hp : p ∈ U) := add_polarCoord_symm_mem_openUpperHalfAnnulus z₀ ha hp
  have hCLM := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℂ) (G := F) (ι := Fin 1) 1 (by simp)
  have hηc : ContinuousOn (polarPullback ω z₀) (Icc (a, 0) (b, π)) :=
    ((hCLM.continuous.comp (hP.continuous_fderiv (by norm_num))).continuousOn).clm_apply
      (hω.comp hP.continuous.continuousOn hmem)
  have hηd (p : ℝ × ℝ) (hp : p ∈ U) : DifferentiableAt ℝ (polarPullback ω z₀) p ∧
      extDeriv (polarPullback ω z₀) p ![(1, 0), (0, 1)] = p.1 • dω (P p) := by
    obtain ⟨h₁, h₂, h₃⟩ := hmemU p hp
    have hdP' : DifferentiableAt ℝ (fderiv ℝ P) p :=
      ((hP.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    refine ⟨((hCLM.differentiable one_ne_zero).differentiableAt.comp p hdP').clm_apply
      ((hd _ h₁ h₂ h₃).1.comp p (hP.differentiable (by norm_num)).differentiableAt), ?_⟩
    rw [← (hd _ h₁ h₂ h₃).2]
    exact extDeriv_pullback_polarCoord_symm_apply z₀ p (hd _ h₁ h₂ h₃).1
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • dω (P p)) (Icc (a, 0) (b, π)) :=
    continuous_fst.continuousOn.smul (hdω.comp hP.continuous.continuousOn hmem)
  have hgreen := integral_prod_Icc_eq_of_extDeriv_eq
    (a := (a, 0)) (b := (b, π)) ⟨hab, Real.pi_pos.le⟩ hηc hηd
    (hcont.integrableOn_compact isCompact_Icc)
  -- The interior integral is the integral of `dω` over the half-annulus.
  rw [integral_comp_polarCoord_symm_Icc_zero_pi _ z₀ ha] at hgreen
  -- The angular edges are the two half-circles, the radial edges the two segments.
  have hneg (z : ℂ) : ω z (fun _ ↦ (-1 : ℂ)) = -ω z (fun _ ↦ 1) := by
    simpa using (ω z).map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℂ))
  have hbot : (∫ r in a..b, polarPullback ω z₀ (r, 0) (fun _ ↦ (1, 0))) =
      ∫ r in a..b, ω (z₀ + r) (fun _ ↦ 1) :=
    intervalIntegral.integral_congr fun r _ ↦ by simp [polarPullback_apply_radial, circleMap]
  have htop : (∫ r in a..b, polarPullback ω z₀ (r, π) (fun _ ↦ (1, 0))) =
      -∫ r in a..b, ω (z₀ - r) (fun _ ↦ 1) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp [polarPullback_apply_radial, circleMap, Complex.exp_mul_I, ← hneg, sub_eq_add_neg]
  simp only [polarPullback_apply_angular] at hgreen
  rw [hgreen, hbot, htop]
  abel

/-- Boundary density integrals over half-circles of a continuous density on the closed upper half
of an annulus depend continuously on the radius. Continuity at the centre is not required. -/
private theorem continuousOn_smul_integral_comp_circleMap_zero_pi [CompleteSpace F]
    {f : ℂ → F} {z₀ : ℂ} {a b : ℝ}
    (hf : ContinuousOn f {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) (ha : 0 ≤ a) :
    ContinuousOn (fun r ↦ r • ∫ θ in 0..π, f (circleMap z₀ r θ)) (Icc a b) := by
  let A := {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hcompact : IsCompact A :=
    (isCompact_setOf_le_norm_sub_le z₀ a b).of_isClosed_subset
      (isClosed_upperHalfAnnulus z₀ a b) fun _ hz ↦ hz.2
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hf
  have hmem (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
      circleMap z₀ r θ ∈ A := circleMap_mem_upperHalfAnnulus ha hr hθ
  have hcont (r : ℝ) (hr : r ∈ Icc a b) :
      ContinuousOn (fun θ ↦ f (circleMap z₀ r θ)) (Icc 0 π) :=
    hf.comp (by unfold circleMap; fun_prop : Continuous (circleMap z₀ r)).continuousOn
      (fun θ hθ ↦ hmem r hr θ hθ)
  have heq (r : ℝ) (hr : r ∈ Icc a b) :
      (∫ θ in 0..π, r • f (circleMap z₀ r θ)) =
        r • ∫ θ in 0..π, f (circleMap z₀ r θ) :=
    (r • ContinuousLinearMap.id ℝ F).intervalIntegral_comp_comm
      (by
        apply ContinuousOn.intervalIntegrable
        simpa only [uIcc_of_le Real.pi_pos.le] using hcont r hr)
  refine ContinuousOn.congr ?_ (fun r hr ↦ (heq r hr).symm)
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine continuousOn_of_dominated (bound := fun _ ↦ b * C) (fun r hr ↦ ?_)
    (fun r hr ↦ ?_) (integrableOn_const (by simp)) ?_
  · exact ((hcont r hr).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc |>.const_smul r
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha.trans hr.1)]
    exact mul_le_mul hr.2 (hC _ (hmem r hr θ (Ioc_subset_Icc_self hθ))) (norm_nonneg _)
      (ha.trans (hr.1.trans hr.2))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact continuous_id.continuousOn.smul
      (hf.comp (by simp only [circleMap]; fun_prop)
        (fun r hr ↦ hmem r hr θ (Ioc_subset_Icc_self hθ)))

variable [CompleteSpace F]

/-- The radial derivative of a half-disc integral is its boundary density integral over the
half-circle. Here the half-disc of radius `t` about `z₀` is `{z | z₀.im ≤ z.im} ∩ ball z₀ t`. The
density need only be continuous on the punctured half-disc and integrable on the whole half-disc,
so the formula does not assume a removable singularity at the centre. -/
theorem hasDerivAt_upperHalfDiscIntegral {f : ℂ → F} {z₀ : ℂ} {R r : ℝ}
    (hint : IntegrableOn f ({z | z₀.im ≤ z.im} ∩ ball z₀ R))
    (hf : ContinuousOn f ({z | z₀.im ≤ z.im} ∩ (ball z₀ R \ {z₀}))) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun t ↦ ∫ z in {z | z₀.im ≤ z.im} ∩ ball z₀ t, f z)
      (r • ∫ θ in 0..π, f (circleMap z₀ r θ)) r := by
  set H : Set ℂ := {z | z₀.im ≤ z.im}
  have hH : MeasurableSet H := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  -- Work on a half-annulus containing the radius, where the boundary density is continuous.
  obtain ⟨a, ha, har⟩ := exists_between hr.1
  obtain ⟨b, hrb, hbR⟩ := exists_between hr.2
  have hsub : {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆
      H ∩ (ball z₀ R \ {z₀}) :=
    fun z hz ↦ ⟨hz.1, by simpa [dist_eq_norm] using hz.2.2.trans_lt hbR, by
      intro he
      have hEq : z = z₀ := he
      exact (ha.trans_le hz.2.1).ne' (by simp [hEq])⟩
  let G (t : ℝ) := t • ∫ θ in 0..π, f (circleMap z₀ t θ)
  have hG : ContinuousOn G (Icc a b) :=
    continuousOn_smul_integral_comp_circleMap_zero_pi (hf.mono hsub) ha.le
  refine ((hG.integral_hasDerivAt_of_mem_Ioo ⟨har, hrb⟩).const_add
    (∫ z in H ∩ ball z₀ a, f z)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds har hrb] with t ht
  -- The half-disc integral differs from the radial primitive by the fixed inner half-disc.
  have hclosed : H ∩ closedBall z₀ t =ᵐ[volume] H ∩ ball z₀ t :=
    Filter.EventuallyEqSet.rfl.inter (volume.addHaar_closedBall_ae_eq_ball z₀ t)
  have hA : {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ t} =
      (H ∩ closedBall z₀ t) \ (H ∩ ball z₀ a) := by
    ext z
    simp only [H, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_closedBall, mem_ball,
      dist_eq_norm, not_and, not_lt]
    tauto
  have hpolar := integral_upperHalfAnnulus_eq_integral_circleMap (f := f) ha.le ht.1.le
    (hf.mono fun z hz ↦ hsub ⟨hz.1, hz.2.1, hz.2.2.trans ht.2.le⟩)
  rw [hA, setIntegral_congr_set (ae_eq_set_sdiff hclosed Filter.EventuallyEqSet.rfl),
    setIntegral_sdiff (hH.inter measurableSet_ball) (hint.mono_set (inter_subset_inter_right _
      (ball_subset_ball (ht.2.trans hbR).le)))
      (inter_subset_inter_right _ (ball_subset_ball ht.1.le))] at hpolar
  rw [← hpolar]
  abel

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem continuousOn_fderivWithin_upper {x₀ : ℂ} {O : Set ℂ} {u : ℂ → V}
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hO : IsOpen O)
    (hu : ContDiffOn ℝ n u ({z : ℂ | x₀.im ≤ z.im} ∩ O)) :
    ContinuousOn (fderivWithin ℝ u {z : ℂ | x₀.im ≤ z.im})
      ({z : ℂ | x₀.im ≤ z.im} ∩ O) := by
  have hdiff := uniqueDiffOn_setOfPred_le_im x₀.im
  refine (hu.continuousOn_fderivWithin (hdiff.inter hO) hn).congr ?_
  intro z hz
  exact (fderivWithin_inter (hO.mem_nhds hz.2)).symm

private def bilinearPullbackOneForm (B : V →L[ℝ] V →L[ℝ] W) (u : E → V) :
    E → E [⋀^Fin 1]→L[ℝ] W :=
  fun z ↦ (ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • B) (u z)).compContinuousLinearMap
    (fderiv ℝ u z)

private theorem contDiffAt_bilinearPullbackOneForm
    (B : V →L[ℝ] V →L[ℝ] W) {u : E → V} {z : E} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (bilinearPullbackOneForm B u) z := by
  exact hu.differentialForm_pullback
    (ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • B)).contDiff.contDiffAt

private theorem extDeriv_bilinearPullbackOneForm_apply
    (B : V →L[ℝ] V →L[ℝ] W) {u : E → V} {z : E} (hu : ContDiffAt ℝ 2 u z) (v w : E) :
    extDeriv (bilinearPullbackOneForm B u) z ![v, w] =
      B (fderiv ℝ u z v) (fderiv ℝ u z w) - B (fderiv ℝ u z w) (fderiv ℝ u z v) := by
  have h := congrArg (fun A ↦ A ![v, w])
    (extDeriv_pullback
      (ω := ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • B))
      (ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • B)).differentiableAt
      hu (by norm_num))
  have hvec : (fun i ↦ fderiv ℝ u z (![v, w] i)) =
      ![fderiv ℝ u z v, fderiv ℝ u z w] := by
    funext i
    fin_cases i <;> rfl
  unfold bilinearPullbackOneForm
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    hvec, ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply] at h
  simpa [← smul_sub, smul_smul] using h


/-- **Green's formula on a closed upper half-annulus.** Let `S` be the closed upper half
`{z | z₀.im ≤ z.im}` of the annulus of radii `0 ≤ a ≤ b` about `z₀`, contained in an open set `O`,
and let `u` be `C²` on `{z | z₀.im ≤ z.im} ∩ O`, up to the line `z.im = z₀.im`, with derivative
`Du` taken within the closed half-plane. The integral over `S` of the alternating part
`B (Du 1) (Du I) - B (Du I) (Du 1)` of a bilinear pairing is the integral of `B u (Du)` over the
positively oriented boundary of `S`: the outer minus the inner half-circle, both from the angle
`0` to `π`, plus the two segments of the diameter, both towards increasing real part. -/
private theorem integral_bilinear_fderivWithin_sub_upperHalfAnnulus
    (B : V →L[ℝ] V →L[ℝ] W) {u : ℂ → V} (z₀ : ℂ) {a b : ℝ} {O : Set ℂ} (hO : IsOpen O)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hSO : {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | z₀.im ≤ z.im} ∩ O)) :
    ∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      (B (fderivWithin ℝ u {z | z₀.im ≤ z.im} z 1) (fderivWithin ℝ u {z | z₀.im ≤ z.im} z I) -
        B (fderivWithin ℝ u {z | z₀.im ≤ z.im} z I) (fderivWithin ℝ u {z | z₀.im ≤ z.im} z 1)) =
      (∫ θ in 0..π, B (u (circleMap z₀ b θ))
        (fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ b θ) (circleMap 0 b θ * I))) -
      (∫ θ in 0..π, B (u (circleMap z₀ a θ))
        (fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ a θ) (circleMap 0 a θ * I))) +
      (∫ r in a..b, B (u (z₀ + r)) (fderivWithin ℝ u {z | z₀.im ≤ z.im} (z₀ + r) 1)) +
      ∫ r in a..b, B (u (z₀ - r)) (fderivWithin ℝ u {z | z₀.im ≤ z.im} (z₀ - r) 1) := by
  set H : Set ℂ := {z | z₀.im ≤ z.im}
  set S : Set ℂ := {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  set Du := fderivWithin ℝ u H
  have hSHO : S ⊆ H ∩ O := fun z hz ↦ ⟨hz.1, hSO hz⟩
  have hDu : ContinuousOn Du S :=
    (continuousOn_fderivWithin_upper (by norm_num) hO hu).mono hSHO
  -- The one-form `B u (Du)`, built from one-sided derivatives.
  let ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] W := fun z ↦
    (ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • B) (u z)).compContinuousLinearMap (Du z)
  have hCLM := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := ℂ) (F := V) (G := W) (ι := Fin 1) 1 (by simp)
  have hω : ContinuousOn ω S :=
    (hCLM.continuous.comp_continuousOn hDu).clm_apply
      ((ContinuousLinearMap.liouvilleFormCLM _).continuous.comp_continuousOn
        (hu.continuousOn.mono hSHO))
  have hdω : ContinuousOn (fun z ↦ B (Du z 1) (Du z I) - B (Du z I) (Du z 1)) S :=
    ((B.continuous.comp_continuousOn (hDu.clm_apply continuousOn_const)).clm_apply
      (hDu.clm_apply continuousOn_const)).sub
      ((B.continuous.comp_continuousOn (hDu.clm_apply continuousOn_const)).clm_apply
        (hDu.clm_apply continuousOn_const))
  -- Away from the diameter, `ω` is the two-sided pullback form.
  have hd (z : ℂ) (h₁ : z₀.im < z.im) (h₂ : a < ‖z - z₀‖) (h₃ : ‖z - z₀‖ < b) :
      DifferentiableAt ℝ ω z ∧
        extDeriv ω z ![1, I] = B (Du z 1) (Du z I) - B (Du z I) (Du z 1) := by
    have hzO : z ∈ O := hSO ⟨h₁.le, h₂.le, h₃.le⟩
    have hopen : IsOpen {w : ℂ | z₀.im < w.im} := isOpen_lt continuous_const continuous_im
    have hH (w : ℂ) (hw : z₀.im < w.im) : H ∈ 𝓝 w :=
      mem_of_superset (hopen.mem_nhds hw) (fun x (hx : z₀.im < x.im) ↦ hx.le)
    have hu2 : ContDiffAt ℝ 2 u z :=
      hu.contDiffAt (Filter.inter_mem (hH z h₁) (hO.mem_nhds hzO))
    have heq : ω =ᶠ[𝓝 z] bilinearPullbackOneForm B u := by
      filter_upwards [hopen.mem_nhds h₁] with w hw
      simp only [ω, bilinearPullbackOneForm, Du, fderivWithin_of_mem_nhds (hH w hw)]
    refine ⟨((contDiffAt_bilinearPullbackOneForm B hu2).differentiableAt
      one_ne_zero).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.extDeriv_eq, extDeriv_bilinearPullbackOneForm_apply B hu2]
    simp only [Du, fderivWithin_of_mem_nhds (hH z h₁)]
  have h := integral_upperHalfAnnulus_eq_of_extDeriv_eq z₀ ha hab hω hdω hd
  simpa [ω, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    smul_smul] using h

/-- If `u` maps the diameter into an isotropic subspace, its area on the closed upper half of
the annulus of radii `0 ≤ a ≤ b` about `z₀`, with derivatives taken within the closed half-plane,
and let `u` map the points of `O` on the line `z.im = z₀.im` into a subspace `L` on which `ω`
vanishes. Then the symplectic area of `u` on `S` is the outer minus the inner half-circle action
for the primitive `λₓ(v) = ½ ω(x, v)`, both half-circles traversed from the angle `0` to `π`: the
diameter contributes nothing. -/
theorem symplecticArea_upperHalfAnnulus_eq [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {u : ℂ → V} (z₀ : ℂ) {a b : ℝ} {O : Set ℂ} (hO : IsOpen O)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hSO : {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | z₀.im ≤ z.im} ∩ O)) {L : Submodule ℝ V}
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    (huL : ∀ z ∈ O, z.im = z₀.im → u z ∈ L) :
    ∫ z in {z : ℂ | z₀.im ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      ω (fderivWithin ℝ u {z | z₀.im ≤ z.im} z 1) (fderivWithin ℝ u {z | z₀.im ≤ z.im} z I) =
      (1 / 2 : ℝ) * ((∫ θ in 0..π, ω (u (circleMap z₀ b θ))
          (fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ b θ) (circleMap 0 b θ * I))) -
        ∫ θ in 0..π, ω (u (circleMap z₀ a θ))
          (fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ a θ) (circleMap 0 a θ * I))) := by
  set H : Set ℂ := {z | z₀.im ≤ z.im}
  let B := ω.toBilinForm.toContinuousBilinearMap
  -- Along the diameter `u` and its derivative lie in `L`, so the diameter terms vanish.
  have hseg (z : ℂ) (hzO : z ∈ O) (hz : z.im = z₀.im) :
      B (u z) (fderivWithin ℝ u H z 1) = 0 := by
    have hzHO : z ∈ H ∩ O := ⟨hz.ge, hzO⟩
    have hline : ∀ᶠ t : ℝ in 𝓝 0, z + t • (1 : ℂ) ∈ O :=
      (Continuous.tendsto' (by fun_prop) 0 z (by simp)).eventually (hO.mem_nhds hzO)
    have him (t : ℝ) : (z + t • (1 : ℂ)).im = z₀.im := by simp [hz]
    have hmem := ((hu.differentiableOn (by norm_num)) z hzHO).hasFDerivWithinAt
      |>.apply_mem_of_eventually_add_smul_sub_mem L.isClosed_of_finiteDimensional
        (hline.mono fun t ht ↦ ⟨(him t).ge, ht⟩)
        (hline.mono fun t ht ↦ L.sub_mem (huL _ ht (him t)) (huL z hzO hz))
    rw [LinearMap.toContinuousBilinearMap_apply, ← fderivWithin_inter (hO.mem_nhds hzO)]
    exact hLω _ (huL z hzO hz) _ hmem
  have hdiam (ε : ℝ) (hε : |ε| = 1) :
      ∫ r in a..b, B (u (z₀ + ε * r)) (fderivWithin ℝ u H (z₀ + ε * r) 1) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    have him : (z₀ + ε * s).im = z₀.im := by simp
    refine hseg _ (hSO ⟨him.ge, ?_⟩) him
    simpa [hε, abs_of_nonneg (ha.trans hs.1)] using hs
  have hright : ∫ r in a..b, B (u (z₀ + r)) (fderivWithin ℝ u H (z₀ + r) 1) = 0 := by
    simpa only [ofReal_one, one_mul] using hdiam 1 (by simp)
  have hleft : ∫ r in a..b, B (u (z₀ - r)) (fderivWithin ℝ u H (z₀ - r) 1) = 0 := by
    simpa only [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg] using hdiam (-1) (by simp)
  have hgreen := integral_bilinear_fderivWithin_sub_upperHalfAnnulus B z₀ hO ha hab hSO hu
  rw [hright, hleft, add_zero, add_zero] at hgreen
  have hB (x y : V) : B x y = ω x y := by simp [B]
  have hskew (x y : V) : B x y - B y x = 2 * ω x y := by
    rw [hB, hB, ← ω.neg_eq]
    ring
  simp only [hskew, integral_const_mul] at hgreen
  simp only [hB] at hgreen
  linarith


private theorem norm_integral_bilinear_le_of_isotropic_endpoints [CompleteSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → V}
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : ContinuousOn γ' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (ha : B (γ a) (γ a) = 0) (hb : B (γ a) (γ b) = 0) :
    ‖∫ t in a..b, B (γ t) (γ' t)‖ ≤
      (‖B‖ * (b - a)) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  let length := ∫ t in a..b, ‖γ' t‖
  have hnorm := hγ'.norm.intervalIntegrable_of_Icc (μ := volume) hab
  have hdist (t : ℝ) (ht : t ∈ Icc a b) : ‖γ t - γ a‖ ≤ length := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono (Icc_subset_Icc_right ht.2)) (fun w hw ↦ hd w ⟨hw.1, hw.2.trans_le ht.2⟩)
      ((hγ'.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (ae_of_all _ fun _ ↦ norm_nonneg _) hnorm)
  have hconst : (∫ t in a..b, B (γ a) (γ' t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((B (γ a)).continuous.comp_continuousOn hγ)
      (fun t ht ↦ (B (γ a)).hasFDerivAt.comp_hasDerivAt t (hd t ht))
      (((B (γ a)).continuous.comp_continuousOn hγ').intervalIntegrable_of_Icc hab)]
    simp only [Function.comp_apply, ha, hb, sub_zero]
  have hsub : (∫ t in a..b, B (γ t) (γ' t)) =
      ∫ t in a..b, B (γ t - γ a) (γ' t) := by
    have hL : IntervalIntegrable (fun t ↦ B (γ t) (γ' t)) volume a b :=
      ((B.continuous.comp_continuousOn hγ).clm_apply hγ').intervalIntegrable_of_Icc hab
    have hR : IntervalIntegrable (fun t ↦ B (γ a) (γ' t)) volume a b :=
      ((B (γ a)).continuous.comp_continuousOn hγ').intervalIntegrable_of_Icc hab
    simp only [map_sub, sub_apply, intervalIntegral.integral_sub hL hR, hconst, sub_zero]
  have hsq : length ^ 2 ≤ (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
    simpa only [length, intervalIntegral.integral_of_le hab, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab)] using
      TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun t ↦ ‖γ' t‖) (Ioc a b)
        (measure_Ioc_lt_top.ne) ((hγ'.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab).1
  rw [hsub]
  calc
    _ ≤ ∫ t in a..b, (‖B‖ * length) * ‖γ' t‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
        (ae_of_all _ fun t ht ↦ ?_) (hnorm.const_mul _)
      exact (B.le_opNorm₂ _ _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdist t (Ioc_subset_Icc_self ht)) B.opNorm_nonneg)
          (norm_nonneg _))
    _ = ‖B‖ * length ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      change (‖B‖ * length) * length = _
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq B.opNorm_nonneg

/-- The action of a boundary half-circle `θ ↦ u (z₀ + r e^{iθ})`, `0 ≤ θ ≤ π`, of a map that is
`C²` up to the line `z.im = z₀.im` and sends it into a subspace `L` on which `ω` vanishes,
is bounded by the energy of the half-circle: the half-circle is an arc with endpoints in `L`. -/
theorem abs_symplecticAction_upperHalfCircle_le [FiniteDimensional ℝ V]
    (ω : SymplecticForm V)
    {u : ℂ → V} {z₀ : ℂ} {O : Set ℂ} (hO : IsOpen O) {r : ℝ} (hr : 0 ≤ r)
    (hrO : ∀ θ ∈ Icc 0 π, circleMap z₀ r θ ∈ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | z₀.im ≤ z.im} ∩ O)) {L : Submodule ℝ V}
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ∈ O, z.im = z₀.im → u z ∈ L) :
    |∫ θ in 0..π, ω (u (circleMap z₀ r θ))
      (fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ r θ) (circleMap 0 r θ * Complex.I))| ≤
      (‖ω.toBilinForm.toContinuousBilinearMap‖ * π) *
      ∫ θ in 0..π, ‖fderivWithin ℝ u {z | z₀.im ≤ z.im} (circleMap z₀ r θ)
        (circleMap 0 r θ * Complex.I)‖ ^ 2 := by
  set H : Set ℂ := {z | z₀.im ≤ z.im}
  set Du := fderivWithin ℝ u H
  have hDu : ContinuousOn Du (H ∩ O) :=
    continuousOn_fderivWithin_upper (by norm_num) hO hu
  have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap z₀ r θ ∈ H ∩ O :=
    ⟨(circleMap_mem_upperHalfAnnulus hr ⟨le_rfl, le_rfl⟩ hθ).1, hrO θ hθ⟩
  have hend (θ : ℝ) (hθ : θ ∈ Icc 0 π) (hs : Real.sin θ = 0) : u (circleMap z₀ r θ) ∈ L :=
    huL _ (hrO θ hθ) (by rw [circleMap_im, hs, mul_zero, add_zero])
  have hcm : Continuous fun θ ↦ circleMap z₀ r θ := continuous_circleMap z₀ r
  have hγ'c : ContinuousOn
      (fun θ ↦ Du (circleMap z₀ r θ) (circleMap 0 r θ * Complex.I)) (Icc 0 π) :=
    (hDu.comp hcm.continuousOn hmem).clm_apply
      ((continuous_circleMap 0 r).mul continuous_const).continuousOn
  -- Inside the half-plane the one-sided derivative is the derivative.
  have hγd (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : HasDerivAt (fun θ ↦ u (circleMap z₀ r θ))
      (Du (circleMap z₀ r θ) (circleMap 0 r θ * Complex.I)) θ := by
    rcases hr.eq_or_lt with rfl | hpos
    · simpa using hasDerivAt_const θ (u z₀)
    have him : z₀.im < (circleMap z₀ r θ).im := by
      rw [circleMap_im, lt_add_iff_pos_right]
      exact mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have hH : H ∈ nhds (circleMap z₀ r θ) :=
      mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds him)
        (fun z (hz : z₀.im < z.im) ↦ hz.le)
    have hdu : HasFDerivAt u (Du (circleMap z₀ r θ)) (circleMap z₀ r θ) := by
      rw [show Du (circleMap z₀ r θ) = fderiv ℝ u (circleMap z₀ r θ) from
        fderivWithin_of_mem_nhds hH]
      exact ((hu.contDiffAt (Filter.inter_mem hH (hO.mem_nhds
        (hrO θ (Ioo_subset_Icc_self hθ))))).differentiableAt (by norm_num)).hasFDerivAt
    exact hdu.comp_hasDerivAt θ (hasDerivAt_circleMap z₀ r θ)
  let B := ω.toBilinForm.toContinuousBilinearMap
  have hB (v w : V) : B v w = ω v w := by simp [B]
  have h0 := hend 0 ⟨le_rfl, Real.pi_pos.le⟩ Real.sin_zero
  have hπ := hend π ⟨Real.pi_pos.le, le_rfl⟩ Real.sin_pi
  simpa only [hB, Real.norm_eq_abs, sub_zero, Function.comp_apply, B] using
    norm_integral_bilinear_le_of_isotropic_endpoints B Real.pi_pos.le
      (hu.continuousOn.comp hcm.continuousOn hmem) hγ'c hγd
      (by simpa only [hB, Function.comp_apply] using hLω _ h0 _ h0)
      (by simpa only [hB, Function.comp_apply] using hLω _ h0 _ hπ)

end JainFirst
