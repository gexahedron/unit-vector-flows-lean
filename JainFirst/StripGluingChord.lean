module

public import JainFirst.StripGluingEquation
public import JainFirst.StripGluingLp
import all JainFirst.StripGluingEquation
import all JainFirst.StripGluingLp
import all JainFirst.StripGluingSplice
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Moving chord coordinates and the Hamiltonian strip defect

Subtracting a time-dependent chord changes the zeroth-order coefficient of the strip
equation. We compute that change exactly, including the time derivative of the chord.
For Hamiltonian affine pregluing, exponential within-strip end bounds give an exponential
defect in the actual strip `Lᵖ` norm. The chord equation is needed only on the open time
interval. No periodicity, extension of the chord equation across the boundary, or fixed
almost complex structure is assumed.

The exponential end bounds are explicit inputs. This file does not deduce them from
finite energy, nor construct curved-boundary moving frames on a manifold.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open TauCeti.Floer TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The principal coefficient after subtracting a moving reference chord. -/
def chordShiftA (A : ℝ × ℝ → V → V →L[ℝ] V) (x : ℝ → V)
    (z : ℝ × ℝ) (y : V) : V →L[ℝ] V := A z (x z.2 + y)

/-- The zeroth-order coefficient after subtracting a chord, with its actual derivative. -/
def chordShiftG (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V)
    (x : ℝ → V) (z : ℝ × ℝ) (y : V) : V :=
  A z (x z.2 + y) (deriv x z.2) + G z (x z.2 + y)

/-- Exact straightening of a time-dependent chord in the coordinate strip equation. -/
theorem coordinateOperator_chord_add
    (A : ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ × ℝ → V → V)
    {x : ℝ → V} {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x z.2) (hξ : DifferentiableAt ℝ ξ z) :
    coordinateOperator A G (fun q ↦ x q.2 + ξ q) z =
      coordinateOperator (chordShiftA A x) (chordShiftG A G x) ξ z := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ x q.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x z.2)) z :=
    hx.hasDerivAt.hasFDerivAt_comp_snd
  have hsum : fderiv ℝ (fun q ↦ x q.2 + ξ q) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv x z.2) + fderiv ℝ ξ z :=
    (hd.add hξ.hasFDerivAt).fderiv
  simp only [coordinateOperator]
  rw [hsum]
  simp only [chordShiftA, chordShiftG, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', zero_smul,
    one_smul, zero_add, map_add]
  abel

/-- If the reference is a stationary strip solution, its straightened residual vanishes. -/
theorem chordShiftG_zero (A : ℝ × ℝ → V → V →L[ℝ] V)
    (G : ℝ × ℝ → V → V) (x : ℝ → V) {z : ℝ × ℝ}
    (hx : A z (x z.2) (deriv x z.2) + G z (x z.2) = 0) :
    chordShiftG A G x z 0 = 0 := by
  simpa only [chordShiftG, add_zero] using hx

/-- Subtracting a chord whose endpoint lies in a boundary plane preserves that plane. -/
theorem chord_add_mem_plane_iff (P : Submodule ℝ V) {x y : V} (hx : x ∈ P) :
    x + y ∈ P ↔ y ∈ P := by
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using P.sub_mem h hx
  · exact P.add_mem hx

private abbrev band : Set (ℝ × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
private abbrev openBand : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1

private theorem contDiffOn_preglue_chord {u v : ℝ × ℝ → V} {x : ℝ → V}
    (hu : ContDiffOn ℝ 2 u band) (hv : ContDiffOn ℝ 2 v band)
    (hx : ContDiffOn ℝ 2 x (Icc 0 1)) (R : ℝ) :
    ContDiffOn ℝ 2 (preglue x u v R) band := by
  have hxc : ContDiffOn ℝ 2 (fun z : ℝ × ℝ ↦ x z.2) band :=
    hx.comp contDiff_snd.contDiffOn fun _ hz ↦ hz.2
  have huR : ContDiffOn ℝ 2 (fun z ↦ u (z + (R, 0))) band :=
    hu.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun _ hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  have hvR : ContDiffOn ℝ 2 (fun z ↦ v (z - (R, 0))) band :=
    hv.comp (contDiff_id.sub contDiff_const).contDiffOn
      (fun _ hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)
  exact (hxc.add ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul
    (huR.sub hxc))).add ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul
      (hvR.sub hxc))

variable [FiniteDimensional ℝ V]

private theorem measurable_hamiltonian_preglue_defect (ω : SymplecticForm V)
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {u v : ℝ × ℝ → V} {x : ℝ → V}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hu : ContDiffOn ℝ 2 u band) (hv : ContDiffOn ℝ 2 v band)
    (hx : ContDiffOn ℝ 2 x (Icc 0 1)) (R : ℝ) :
    AEStronglyMeasurable
      (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (preglue x u v R)) stripMeasure := by
  let w := preglue x u v R
  have hw : ContDiffOn ℝ 2 w openBand :=
    (contDiffOn_preglue_chord hu hv hx R).mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hO : IsOpen openBand := isOpen_univ.prod isOpen_Ioo
  have hd := hw.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hJw : ContinuousOn (fun z ↦ J z.2 (w z)) openBand :=
    hJ.comp_continuousOn (continuous_snd.continuousOn.prodMk hw.continuousOn)
  have hXw : ContinuousOn
      (fun z ↦ ω.hamiltonianVectorField (H z.2) (w z)) openBand :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hH).continuous.comp_continuousOn
      (continuous_snd.continuousOn.prodMk hw.continuousOn)
  have hF : ContinuousOn
      (ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) w) openBand := by
    have heq : ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) w =
        fun z ↦ fderiv ℝ w z (1, 0) +
          J z.2 (w z) (fderiv ℝ w z (0, 1) - ω.hamiltonianVectorField (H z.2) (w z)) := by
      funext z
      simp only [SymplecticForm.floerOperator_def,
        SymplecticForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
        stdComplexLineReal_eq, stdComplexLineImag_eq]
    rw [heq]
    exact (hd.clm_apply continuousOn_const).add
      (hJw.clm_apply ((hd.clm_apply continuousOn_const).sub hXw))
  rw [stripMeasure_eq_openBand]
  exact hF.aestronglyMeasurable hO.measurableSet

omit [FiniteDimensional ℝ V] in
private theorem eventually_translated_chord_bounds
    {u v : ℝ × ℝ → V} {x : ℝ → V} {X : ℝ → V} {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖u (s, t) - x t‖ +
          ‖fderivWithin ℝ u band (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
          C * Real.exp (-(δ * s)))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v band (s, t) ∧
        ‖v (s, t) - x t‖ +
          ‖fderivWithin ℝ v band (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)‖ ≤
          C * Real.exp (δ * s)) :
    ∃ K > 0, ∀ᶠ R : ℝ in atTop, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ u (z + (R, 0)) ∧ DifferentiableAt ℝ v (z - (R, 0)) ∧
      ‖u (z + (R, 0)) - x z.2‖ +
        ‖fderiv ℝ u (z + (R, 0)) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X z.2)‖ ≤
        K * Real.exp (-(δ * R)) ∧
      ‖v (z - (R, 0)) - x z.2‖ +
        ‖fderiv ℝ v (z - (R, 0)) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X z.2)‖ ≤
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
    exact Real.exp_le_exp.mpr (by nlinarith [hz.1.1])
  · rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.exp_le_exp.mpr (by nlinarith [hz.1.2])

/-- Hamiltonian pregluing at a possibly nonconstant chord has exponentially small
defect in the strip equation `Lᵖ` norm. The input bounds use derivatives within the closed
strip, so no extension across either Lagrangian side is required. -/
theorem exists_eventually_chord_preglue_defect_Lp_le_exp
    (ω : SymplecticForm V) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {u v : ℝ × ℝ → V} {x : ℝ → V} {C δ : ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ContDiffOn ℝ 2 x (Icc 0 1))
    (hxH : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hC : 0 < C) (hδ : 0 < δ)
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ Icc (0 : ℝ) 1))
    (hv : ContDiffOn ℝ 2 v (univ ×ˢ Icc (0 : ℝ) 1))
    (hendu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖u (s, t) - x t‖ +
          ‖fderivWithin ℝ u (univ ×ˢ Icc (0 : ℝ) 1) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(δ * s)))
    (hendv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t) ∧
        ‖v (s, t) - x t‖ +
          ‖fderivWithin ℝ v (univ ×ˢ Icc (0 : ℝ) 1) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (δ * s))
    (huF : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1,
      ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) v z = 0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ A > 0, ∀ᶠ R : ℝ in atTop, ∃ e : Lp V p stripMeasure,
      e =ᵐ[stripMeasure] ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0)
        (fun z ↦ H z.2) (preglue x u v R) ∧ ‖e‖ ≤ A * Real.exp (-(δ * R)) := by
  obtain ⟨K, hK, hends⟩ := eventually_translated_chord_bounds hC hδ hendu hendv
  let X : ℝ → V → V := fun t ↦ ω.hamiltonianVectorField (H t)
  have hX : ContDiff ℝ 1 (uncurry X) := ω.contDiff_hamiltonianVectorField_uncurry hH
  obtain ⟨ε, hε, L, hL⟩ := isCompact_Icc.exists_pos_forall_norm_sub_le_mul
    (fun _ _ ↦ hX.contDiffAt) hx.continuousOn
  have hxc : ContinuousOn (fun q : ℝ × V ↦ x q.1)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) ε) :=
    hx.continuousOn.comp continuous_fst.continuousOn fun _ h ↦ h.1
  have hJc : ContinuousOn (fun q : ℝ × V ↦ J q.1 (x q.1 + q.2))
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : V) ε) :=
    hJ.comp_continuousOn (continuous_fst.continuousOn.prodMk
      (hxc.add continuous_snd.continuousOn))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : V) ε)).exists_bound_of_continuousOn hJc
  let M' := max M 0
  let L' := max L 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hL' : 0 ≤ L' := le_max_right _ _
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (-(δ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hsmall : ∀ᶠ R : ℝ in atTop, 2 * K * Real.exp (-(δ * R)) ≤ ε := by
    have ht : Tendsto (fun R : ℝ ↦ 2 * K * Real.exp (-(δ * R))) atTop (𝓝 0) := by
      simpa using hexp.const_mul (2 * K)
    exact (ht.eventually_lt_const hε).mono fun _ h ↦ h.le
  let B := cutoffDerivativeBound
  have hB : 0 ≤ B := cutoffDerivativeBound_nonneg
  let A := (((1 + M') * (1 + B) + M' * L') * (2 * K))
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A * (2 : ℝ) ^ (1 / p.toReal), by positivity, ?_⟩
  filter_upwards [hends, hsmall] with R hR hs
  let f := ω.floerOperator (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2)
    (preglue x u v R)
  have hneck : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ‖f z‖ ≤ A * Real.exp (-(δ * R)) := by
    intro z hz
    have he := hR z hz
    have hval : ‖preglue x u v R z - x z.2‖ ≤ 2 * K * Real.exp (-(δ * R)) := by
      refine norm_preglue_sub_le.trans ?_
      linarith [norm_nonneg
        (fderiv ℝ u (z + (R, 0)) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X z.2 (x z.2))),
        norm_nonneg (fderiv ℝ v (z - (R, 0)) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X z.2 (x z.2)))]
    have hval' := hval.trans hs
    have hJw : ‖J z.2 (preglue x u v R z)‖ ≤ M' := by
      have := hM (z.2, preglue x u v R z - x z.2)
        ⟨Ioo_subset_Icc_self hz.2, by simpa using hval'⟩
      simpa [M'] using this.trans (le_max_left M 0)
    have hXw : ‖X z.2 (preglue x u v R z) - X z.2 (x z.2)‖ ≤
        L' * ‖preglue x u v R z - x z.2‖ :=
      (hL z.2 (Ioo_subset_Icc_self hz.2) _ hval').trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    have hF := ω.norm_floerOperator_preglue_le (J := fun z ↦ J z.2)
      (hxH z.2 hz.2) he.1 he.2.1 hJw hL' hXw
      (abs_deriv_cutoff_le z.1) (abs_deriv_cutoff_le (-z.1))
    refine hF.trans ?_
    calc
      _ ≤ ((1 + M') * (1 + B) + M' * L') *
          (2 * (K * Real.exp (-(δ * R)))) :=
        mul_le_mul_of_nonneg_left (by linarith [he.2.2.1, he.2.2.2]) (by positivity)
      _ = _ := by dsimp [A]; ring
  have hO : MeasurableSet openBand := MeasurableSet.univ.prod measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (openBand.indicator f) stripMeasure :=
    (measurable_hamiltonian_preglue_defect ω hH hJ hu hv hx R).indicator hO
  have hbound : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖openBand.indicator f z‖ ≤ A * Real.exp (-(δ * R)) := by
    intro z hz
    by_cases hzo : z ∈ openBand
    · rw [indicator_of_mem hzo]
      exact hneck z ⟨hz.1, hzo.2⟩
    · rw [indicator_of_notMem hzo, norm_zero]
      positivity
  have hsupport : ∀ z ∈ band, 1 < |z.1| → openBand.indicator f z = 0 := by
    intro z _ hs
    by_cases hzo : z ∈ openBand
    · rw [indicator_of_mem hzo]
      rcases lt_abs.mp hs with hpos | hneg
      · exact (ω.floerOperator_preglue_of_one_lt J H x u v R hpos).trans
          (hvF _ ⟨mem_univ _, by simpa using hzo.2⟩)
      · exact (ω.floerOperator_preglue_of_lt_neg_one J H x u v R (by linarith)).trans
          (huF _ ⟨mem_univ _, by simpa using hzo.2⟩)
    · exact indicator_of_notMem hzo _
  obtain ⟨e, he, hn⟩ := exists_stripLp_of_neck_bound hmeas (by positivity) hbound hsupport p
  have hmask : openBand.indicator f =ᵐ[stripMeasure] f := by
    rw [stripMeasure_eq_openBand]
    exact (ae_restrict_mem hO).mono fun _ hz ↦ indicator_of_mem hz _
  exact ⟨e, he.trans hmask, hn.trans_eq (by ring)⟩

end JainFirst.StripGluing
