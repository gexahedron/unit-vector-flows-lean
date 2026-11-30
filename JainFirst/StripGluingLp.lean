module

public import JainFirst.StripGluingPreglue
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Prod
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The pregluing defect in the strip equation norm

An error supported in the fixed neck has `Lᵖ` norm at most `2^(1/p)` times its pointwise
bound. For the affine strip pregluing the error vanishes off that neck, so GLU1's exponential
pointwise estimate gives exponential decay in the actual `Lᵖ` equation space. Measurability
is proved from smoothness on the strip; no extension across its boundary is required.

The coordinate exponential end bounds remain explicit. The identification with a global
manifold equation in a boundary Banach chart is not claimed here.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.Floer TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

private abbrev band : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
private abbrev openBand : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
private abbrev neck : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

variable {V : Type*} [NormedAddCommGroup V]

private theorem measure_neck : stripMeasure neck = 2 := by
  rw [stripMeasure_eq_prod, Measure.prod_prod]
  norm_num [Measure.restrict_apply, Real.volume_Icc]

/-- A measurable error supported in the width-two strip neck defines an `Lᵖ` equation term,
with norm at most `2^(1/p)` times its pointwise bound. This also covers `p = ∞`. -/
theorem exists_stripLp_of_neck_bound {f : ℝ × ℝ → V}
    (hf : AEStronglyMeasurable f stripMeasure) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖f z‖ ≤ C)
    (hsupport : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1, 1 < |z.1| → f z = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e : Lp V p stripMeasure, e =ᵐ[stripMeasure] f ∧
      ‖e‖ ≤ C * (2 : ℝ) ^ (1 / p.toReal) := by
  have hK : MeasurableSet neck := measurableSet_Icc.prod measurableSet_Icc
  have hfinite : stripMeasure neck ≠ ⊤ := by rw [measure_neck]; norm_num
  let g : Lp ℝ p stripMeasure := indicatorConstLp p hK hfinite C
  have hle : ∀ᵐ z ∂stripMeasure, ‖f z‖ ≤ ‖g z‖ := by
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hK) (hμs := hfinite) (c := C),
      ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hg hz
    rw [hg]
    by_cases hzn : z ∈ neck
    · rw [indicator_of_mem hzn, Real.norm_of_nonneg hC]
      exact hbound z hzn
    · have hs : 1 < |z.1| := by
        by_contra hs
        exact hzn ⟨abs_le.mp (not_lt.mp hs), hz.2⟩
      rw [indicator_of_notMem hzn, hsupport z hz hs, norm_zero, norm_zero]
  have hmem : MemLp f p stripMeasure := MemLp.of_le (Lp.memLp g) hf hle
  refine ⟨hmem.toLp f, hmem.coeFn_toLp, ?_⟩
  calc
    ‖hmem.toLp f‖ ≤ ‖g‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [hle, hmem.coeFn_toLp] with z hz he
      rwa [he])
    _ ≤ C * (2 : ℝ) ^ (1 / p.toReal) := by
      have h := norm_indicatorConstLp_le (p := p) (hs := hK) (hμs := hfinite) (c := C)
      simpa only [g, Real.norm_of_nonneg hC, measureReal_def, measure_neck,
        ENNReal.toReal_ofNat] using h

private theorem stripMeasure_eq_openBand : stripMeasure = volume.restrict openBand := by
  rw [stripMeasure_eq_prod, Measure.restrict_congr_set (μ := volume (α := ℝ))
    (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm, Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ]

variable [NormedSpace ℝ V]

private theorem contDiffOn_preglue_const {u v : ℝ × ℝ → V} {a : V}
    (hu : ContDiffOn ℝ 2 u band) (hv : ContDiffOn ℝ 2 v band) (R : ℝ) :
    ContDiffOn ℝ 2 (preglue (fun _ ↦ a) u v R) band := by
  have huR : ContDiffOn ℝ 2 (fun z ↦ u (z + (R, 0))) band :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  have hvR : ContDiffOn ℝ 2 (fun z ↦ v (z - (R, 0))) band :=
    hv.comp (contDiff_id.sub contDiff_const).contDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  have heq : preglue (fun _ ↦ a) u v R = fun z ↦ a +
      pregluingCutoff z.1 • (u (z + (R, 0)) - a) +
        pregluingCutoff (-z.1) • (v (z - (R, 0)) - a) := rfl
  rw [heq]
  apply ((contDiffOn_const.add
    ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul
      (huR.sub contDiffOn_const))).add
    ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul
      (hvR.sub contDiffOn_const))).congr
  intro z _
  rfl

private theorem measurable_preglue_defect [FiniteDimensional ℝ V] (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {u v : ℝ × ℝ → V} {a : V}
    (hJ : Continuous (uncurry J)) (hu : ContDiffOn ℝ 2 u band)
    (hv : ContDiffOn ℝ 2 v band) (R : ℝ) :
    AEStronglyMeasurable
      (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R)) stripMeasure := by
  let w := preglue (fun _ ↦ a) u v R
  have hw : ContDiffOn ℝ 2 w openBand :=
    (contDiffOn_preglue_const hu hv R).mono (prod_mono le_rfl Ioo_subset_Icc_self)
  have hO : IsOpen openBand := isOpen_univ.prod isOpen_Ioo
  have hd := hw.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hJw : ContinuousOn (fun z ↦ J z.2 (w z)) openBand :=
    hJ.comp_continuousOn (continuous_snd.continuousOn.prodMk hw.continuousOn)
  have hF : ContinuousOn
      (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) w) openBand := by
    have heq : ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) w =
        fun z ↦ fderiv ℝ w z stdComplexLineReal +
          J z.2 (w z) (fderiv ℝ w z stdComplexLineImag) := by
      funext z
      simp only [SymplecticForm.floerOperator_def, SymplecticForm.hamiltonianVectorField_const,
        Pi.zero_apply, sub_zero]
    rw [heq]
    exact (hd.clm_apply continuousOn_const).add
      (hJw.clm_apply (hd.clm_apply continuousOn_const))
  rw [stripMeasure_eq_openBand]
  exact hF.aestronglyMeasurable hO.measurableSet

/-- GLU1's coordinate end estimates give exponentially small pregluing error in `Lᵖ` of
the entire strip. The norm estimate has a constant independent of the gluing length.
The two coordinate strips need only be `C²` on the closed strip. -/
theorem exists_eventually_preglue_defect_Lp_le_exp [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {u v : ℝ × ℝ → V} {a : V} {C δ : ℝ}
    (hJ : Continuous (uncurry J)) (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContDiffOn ℝ 2 v (univ ×ˢ Icc (0 : ℝ) 1))
    (hendu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ u (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderiv ℝ u (s, t)‖ ≤ C * Real.exp (-(δ * s)))
    (hendv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ v (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderiv ℝ v (s, t)‖ ≤ C * Real.exp (δ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A > 0, ∀ᶠ R : ℝ in atTop, ∃ e : Lp V p stripMeasure,
      e =ᵐ[stripMeasure] ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R) ∧ ‖e‖ ≤ A * Real.exp (-(δ * R)) := by
  obtain ⟨A, hA⟩ := exists_eventually_preglue_defect_le_exp ω hJ hδ hendu hendv huF hvF
  refine ⟨(max A 0 + 1) * (2 : ℝ) ^ (1 / p.toReal), by positivity, ?_⟩
  filter_upwards [hA] with R hR
  have hsupport : ∀ z ∈ band, 1 < |z.1| →
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R) z = 0 := by
    intro z hz hs
    rcases lt_abs.mp hs with hpos | hneg
    · rw [ω.floerOperator_preglue_of_one_lt J (fun _ _ ↦ 0) (fun _ ↦ a) u v R hpos]
      exact hvF _ ⟨mem_univ _, by simpa using hz.2⟩
    · rw [ω.floerOperator_preglue_of_lt_neg_one J (fun _ _ ↦ 0) (fun _ ↦ a) u v R
        (by linarith)]
      exact huF _ ⟨mem_univ _, by simpa using hz.2⟩
  obtain ⟨e, he, hnorm⟩ := exists_stripLp_of_neck_bound
    (measurable_preglue_defect ω hJ hu hv R)
    (C := (max A 0 + 1) * Real.exp (-(δ * R))) (by positivity)
    (fun z hz ↦ (hR z ⟨mem_univ _, hz.2⟩).trans
      (mul_le_mul_of_nonneg_right ((le_max_left A 0).trans (by linarith))
        (Real.exp_nonneg _))) hsupport p
  refine ⟨e, he, hnorm.trans_eq ?_⟩
  ring

private theorem band_mem_nhds {z : ℝ × ℝ} (hz : z.2 ∈ Ioo (0 : ℝ) 1) :
    band ∈ 𝓝 z :=
  mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)
    (prod_mono le_rfl Ioo_subset_Icc_self)

private theorem eventually_translated_within_end_bounds {u v : ℝ × ℝ → V} {a : V}
    {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u band (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderivWithin ℝ u band (s, t)‖ ≤ C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v band (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderivWithin ℝ v band (s, t)‖ ≤ C * Real.exp (δ * s)) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ u (z + (R, 0)) ∧ DifferentiableAt ℝ v (z - (R, 0)) ∧
      ‖u (z + (R, 0)) - a‖ + ‖fderiv ℝ u (z + (R, 0))‖ ≤
        K * Real.exp (-(δ * R)) ∧
      ‖v (z - (R, 0)) - a‖ + ‖fderiv ℝ v (z - (R, 0))‖ ≤
        K * Real.exp (-(δ * R)) := by
  obtain ⟨su, hsu⟩ := eventually_atTop.mp hu
  obtain ⟨sv, hsv⟩ := eventually_atBot.mp hv
  refine ⟨C * Real.exp δ, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (su + 1) (1 - sv))] with R hR
  intro z hz
  have hu' := hsu (z.1 + R) (by
    have := (le_max_left (su + 1) (1 - sv)).trans hR
    linarith [hz.1.1]) z.2 (Ioo_subset_Icc_self hz.2)
  have hv' := hsv (z.1 - R) (by
    have := (le_max_right (su + 1) (1 - sv)).trans hR
    linarith [hz.1.2]) z.2 (Ioo_subset_Icc_self hz.2)
  have hnu := band_mem_nhds (z := (z.1 + R, z.2)) hz.2
  have hnv := band_mem_nhds (z := (z.1 - R, z.2)) hz.2
  rw [fderivWithin_of_mem_nhds hnu] at hu'
  rw [fderivWithin_of_mem_nhds hnv] at hv'
  have hzu : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
  have hzv : z - (R, 0) = (z.1 - R, z.2) := by ext <;> simp
  rw [hzu, hzv]
  refine ⟨hu'.1.differentiableAt hnu, hv'.1.differentiableAt hnv,
    hu'.2.trans ?_, hv'.2.trans ?_⟩
  · rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [hz.1.1]
  · rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    nlinarith [hz.1.2]

/-- Exponential control of the coordinate equation on the neck, directly from within-strip
end derivatives. This local result requires no equation or chart on the component cores. -/
theorem exists_eventually_preglue_neck_defect_le_exp_of_within [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {u v : ℝ × ℝ → V} {a : V} {C δ : ℝ}
    (hJ : Continuous (uncurry J)) (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
          C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
          C * Real.exp (δ * s)) :
    ∃ A > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R) z‖ ≤ A * Real.exp (-(δ * R)) := by
  obtain ⟨K, hK, hends⟩ := eventually_translated_within_end_bounds hC hδ hu hv
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall a 1)).exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨B, hB⟩ := exists_abs_deriv_pregluingCutoff_le
  let M' := max M 0
  let B' := max B 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hB' : 0 ≤ B' := le_max_right _ _
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsmall : ∀ᶠ R : ℝ in atTop, 2 * K * Real.exp (-(δ * R)) ≤ 1 := by
    have hlim : Tendsto (fun R : ℝ ↦ 2 * K * Real.exp (-(δ * R))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul (2 * K)
    exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
  refine ⟨(1 + M') * (1 + B') * (2 * K), by positivity, ?_⟩
  filter_upwards [hends, hsmall] with R hR hs
  intro z hz
  have he := hR z hz
  have hval : ‖preglue (fun _ ↦ a) u v R z - a‖ ≤ 2 * K * Real.exp (-(δ * R)) := by
    have hn := norm_preglue_sub_le (x := fun _ ↦ a) (u := u) (v := v) (R := R) (z := z)
    have huval := (le_add_of_nonneg_right (norm_nonneg _)).trans he.2.2.1
    have hvval := (le_add_of_nonneg_right (norm_nonneg _)).trans he.2.2.2
    linarith
  have hJw : ‖J z.2 (preglue (fun _ ↦ a) u v R z)‖ ≤ M' :=
    (hM (z.2, preglue (fun _ ↦ a) u v R z)
      ⟨Ioo_subset_Icc_self hz.2, by
        simpa only [mem_closedBall, dist_eq_norm] using hval.trans hs⟩).trans
        (le_max_left _ _)
  have hF := ω.norm_floerOperator_preglue_le (J := fun z ↦ J z.2)
    (H := fun _ _ ↦ 0) (x := fun _ ↦ a) (B := B')
    (by simpa only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply] using
      hasDerivAt_const z.2 a) he.1 he.2.1 hJw (L := 0) le_rfl
    (by simp only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply,
      sub_self, norm_zero, zero_mul, le_refl])
    ((hB z.1).trans (le_max_left _ _)) ((hB (-z.1)).trans (le_max_left _ _))
  simp only [SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply,
    ContinuousLinearMap.smulRight_zero, sub_zero, mul_zero, add_zero] at hF
  refine hF.trans ?_
  have hsum := add_le_add he.2.2.1 he.2.2.2
  calc
    _ ≤ ((1 + M') * (1 + B')) * (2 * (K * Real.exp (-(δ * R)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The exponential `Lᵖ` defect estimate using the within-strip end derivatives supplied
by `StripEndsc`. Full derivatives are needed only in the open strip; the two null boundary
lines are removed before applying the finite-neck norm estimate. -/
theorem exists_eventually_preglue_defect_Lp_le_exp_of_within [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V}
    {u v : ℝ × ℝ → V} {a : V} {C δ : ℝ}
    (hJ : Continuous (uncurry J)) (hC : 0 < C) (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContDiffOn ℝ 2 v (univ ×ˢ Icc (0 : ℝ) 1))
    (hendu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖u (s, t) - a‖ + ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
          C * Real.exp (-(δ * s)))
    (hendv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖v (s, t) - a‖ + ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t)‖ ≤
          C * Real.exp (δ * s))
    (huF : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v z = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A > 0, ∀ᶠ R : ℝ in atTop, ∃ e : Lp V p stripMeasure,
      e =ᵐ[stripMeasure] ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (preglue (fun _ ↦ a) u v R) ∧ ‖e‖ ≤ A * Real.exp (-(δ * R)) := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_eventually_preglue_neck_defect_le_exp_of_within ω hJ hC hδ hendu hendv
  refine ⟨A * (2 : ℝ) ^ (1 / p.toReal), by positivity, ?_⟩
  filter_upwards [hbound] with R hR
  let f := ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    (preglue (fun _ ↦ a) u v R)
  have hO : MeasurableSet openBand := MeasurableSet.univ.prod measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (openBand.indicator f) stripMeasure :=
    (measurable_preglue_defect ω hJ hu hv R).indicator hO
  have hneck : ∀ z ∈ neck, ‖openBand.indicator f z‖ ≤ A * Real.exp (-(δ * R)) := by
    intro z hz
    by_cases hzo : z ∈ openBand
    · rw [indicator_of_mem hzo]
      exact hR z ⟨hz.1, hzo.2⟩
    · rw [indicator_of_notMem hzo, norm_zero]
      positivity
  have hsupport : ∀ z ∈ band, 1 < |z.1| → openBand.indicator f z = 0 := by
    intro z _ hs
    by_cases hzo : z ∈ openBand
    · rw [indicator_of_mem hzo]
      rcases lt_abs.mp hs with hpos | hneg
      · exact (ω.floerOperator_preglue_of_one_lt J (fun _ _ ↦ 0) (fun _ ↦ a) u v R
          hpos).trans (hvF _ ⟨mem_univ _, by simpa using hzo.2⟩)
      · exact (ω.floerOperator_preglue_of_lt_neg_one J (fun _ _ ↦ 0) (fun _ ↦ a) u v R
          (by linarith)).trans (huF _ ⟨mem_univ _, by simpa using hzo.2⟩)
    · exact indicator_of_notMem hzo _
  obtain ⟨e, he, hn⟩ := exists_stripLp_of_neck_bound hmeas (by positivity) hneck hsupport p
  have hmask : openBand.indicator f =ᵐ[stripMeasure] f := by
    rw [stripMeasure_eq_openBand]
    exact (ae_restrict_mem hO).mono fun z hz ↦ indicator_of_mem hz _
  refine ⟨e, he.trans hmask, hn.trans_eq ?_⟩
  ring

end JainFirst.StripGluing
