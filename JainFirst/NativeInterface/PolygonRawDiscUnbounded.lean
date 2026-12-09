module

public import JainFirst.NativeInterface.PolygonRawDiscDefect
public import JainFirst.NativeInterface.PolygonEndTest
public import JainFirst.NativeInterface.PolygonEndTestTranslate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The unscaled disc expression is unbounded in the cylindrical polygon norm

The tests are smooth and compactly supported in the actual punctured disc.
Moving their support down its output collar preserves the native raw-jet
bound while the Euclidean-coordinate residual gains an unbounded factor.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer.StripLikeEnd
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

private theorem norm_to_centre_shift (z : ℂ) (s : ℝ) :
    dist (z + (s : ℂ)) polygonEndTestCentre = dist z (polygonEndTestCentre - (s : ℂ)) := by
  calc
    dist (z + (s : ℂ)) polygonEndTestCentre =
        dist (z + (s : ℂ)) (polygonEndTestCentre - (s : ℂ) + (s : ℂ)) :=
      congrArg (dist (z + (s : ℂ))) (sub_add_cancel polygonEndTestCentre (s : ℂ)).symm
    _ = _ := dist_add_right _ _ _

private theorem testCentre_band {z : ℂ} (hz : z ∈ closedBall polygonEndTestCentre (1 / 8)) :
    z.re ≤ -7 / 8 ∧ z.im ∈ Icc (1 / 4) (3 / 4) := by
  have hh := mem_closedBall_iff_norm.1 hz
  have hre := (Complex.abs_re_le_norm (z - polygonEndTestCentre)).trans hh
  have him := (Complex.abs_im_le_norm (z - polygonEndTestCentre)).trans hh
  rw [Complex.sub_re, show polygonEndTestCentre.re = -1 by norm_num [polygonEndTestCentre, Complex.mul_re]] at hre
  rw [Complex.sub_im, show polygonEndTestCentre.im = 1/2 by norm_num [polygonEndTestCentre, Complex.mul_im]] at him
  obtain ⟨_, hr⟩ := abs_le.1 hre
  obtain ⟨hi, ht⟩ := abs_le.1 him
  exact ⟨by linarith, ⟨by linarith, by linarith⟩⟩

private theorem endUntranslatedJet_memLp (δ : ℝ) (p : ℝ≥0∞) :
    MemLp (polygonEndUntranslatedJet δ polygonEndTestProfile) p (volume : Measure ℂ) := by
  have hc := contDiff_polygonEndTestProfile.continuous
  have hd := contDiff_polygonEndTestProfile.continuous_fderiv (by simp)
  have hjet : Continuous (polygonEndUntranslatedJet δ polygonEndTestProfile) :=
    hc.prodMk (((hd.clm_apply continuous_const).add (continuous_const.mul hc)).prodMk
      (hd.clm_apply continuous_const))
  apply hjet.memLp_of_hasCompactSupport
  apply (isCompact_closedBall polygonEndTestCentre (1 / 8)).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hnot
  have hη : z ∉ tsupport polygonEndTestProfile := fun h ↦ hnot (tsupport_polygonEndTestProfile h)
  have h0 : polygonEndTestProfile z = 0 := image_eq_zero_of_notMem_tsupport hη
  have hd0 : fderiv ℝ polygonEndTestProfile z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hη (tsupport_fderiv_subset ℝ h))
  exact hz (by simp [polygonEndUntranslatedJet, h0, hd0])

private theorem support_weightedJet_subset_tsupport {n : ℕ} (S : SobolevData) (d : Domain n)
    (ξ : ℂ → ℝ) : support (weightedJet S d ξ) ⊆ tsupport ξ := by
  intro z hz
  by_contra hnot
  have hloc : ξ =ᶠ[𝓝 z] (fun _ : ℂ ↦ 0) := by
    filter_upwards [(isClosed_tsupport ξ).isOpen_compl.mem_nhds hnot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact hz (by simp [weightedJet, hloc.self_of_nhds,
    (hloc.fderivWithin_eq_of_nhds (s := d.surface) (𝕜 := ℝ))])

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}

/-- Even on compactly supported scalar lines in the flat target, the
frozen unscaled disc representative has no bounded cylindrical-jet estimate. -/
theorem not_exists_bound_polygonRawDiscDefect (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ⊤) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ξ : ℂ → ℝ, ContDiff ℝ ∞ ξ →
        (∃ K : Set ℂ, IsCompact K ∧ K ⊆ Floer.openDisc ∧ tsupport ξ ⊆ K) →
        eLpNorm (polygonRawDiscDefect S ξ) p S.measure ≤
          C * eLpNorm (weightedJet S d ξ) p S.measure := by
  rintro ⟨C, hCtop, hCbd⟩
  let a := D.endChart 0
  let U := coordinateInterior (0 : Fin (n + 1))
  let W := a.complexFun '' U
  let ν := (volume : Measure ℂ).restrict U
  let g := polygonEndUntranslatedJet δ polygonEndTestProfile
  let q := eLpNorm g p (volume : Measure ℂ)
  let m := ((volume : Measure ℂ) (ball 0 (1 / 16 : ℝ))) ^ (1 / p.toReal)
  have hq := endUntranslatedJet_memLp δ p
  have hCq : C * q ≠ ⊤ := ENNReal.mul_ne_top hCtop hq.eLpNorm_lt_top.ne
  have hm_pos : 0 < m :=
    ENNReal.rpow_pos_of_nonneg
      (measure_ball_pos (volume : Measure ℂ) 0 (by norm_num)) (by positivity)
  have hm_fin : m ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  let ε := m.toReal / (2 * (1 + (C * q).toReal))
  have hε : 0 < ε := div_pos (ENNReal.toReal_pos hm_pos.ne' hm_fin) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atBot.1 (a.eventually_norm_deriv_output_le hε)
  let s : ℝ := 1 - min R 0
  let K := closedBall (polygonEndTestCentre - (s : ℂ)) (1 / 8)
  let T := polygonEndWeightedTranslate δ s polygonEndTestProfile
  have hKcoords (z : ℂ) (hz : z ∈ K) : z.re ≤ R ∧ z ∈ U ∧ z.im ∈ Icc (1 / 4) (3 / 4) := by
    have hz' : z + (s : ℂ) ∈ closedBall polygonEndTestCentre (1 / 8) := by
      rw [mem_closedBall, norm_to_centre_shift]
      exact hz
    have hb := testCentre_band hz'
    rw [Complex.add_re, Complex.ofReal_re] at hb
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at hb
    have hminR := min_le_left R (0 : ℝ)
    have hmin0 := min_le_right R (0 : ℝ)
    exact ⟨by linarith [hb.1, show s = 1 - min R 0 from rfl],
      (mem_output_coordinateInterior_iff z).2
        ⟨by linarith [hb.1, show s = 1 - min R 0 from rfl], ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩,
      hb.2⟩
  have hTK : tsupport T ⊆ K := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra hzK
    have hη : z + (s : ℂ) ∉ tsupport polygonEndTestProfile := by
      intro h
      have h := tsupport_polygonEndTestProfile h
      rw [mem_closedBall, norm_to_centre_shift] at h
      exact hzK h
    have hη0 := image_eq_zero_of_notMem_tsupport hη
    exact hz (by simp [T, polygonEndWeightedTranslate, hη0])
  let ξ := a.pushInteriorTest T
  obtain ⟨hξ, hξK, hξD, hξsupp⟩ := a.pushInteriorTest_smooth_support
    (contDiff_polygonEndWeightedTranslate contDiff_polygonEndTestProfile δ s)
    (isCompact_closedBall _ _) (fun z hz ↦ (hKcoords z hz).2.1) hTK
  have hξBound := hCbd ξ hξ ⟨a.complexFun '' K, hξK, hξD, hξsupp⟩
  have hdisc := DiscBoundaryExpansion.openDisc_subset_surface d
  have hmeasJet : AEStronglyMeasurable (weightedJet S d ξ) S.measure := by
    have hcond : ContinuousOn (weightedJet S d ξ) Floer.openDisc := by
      have hder := hξ.continuous_fderiv (by simp)
      apply ((hS.2.2.1.continuousOn.mono hdisc).smul
        (hξ.continuous.continuousOn.prodMk
          ((hder.continuousOn.clm_apply (hS.1.continuousOn.mono hdisc)).prodMk
            (hder.continuousOn.clm_apply (hS.2.1.continuousOn.mono hdisc))))).congr
      intro z hz
      rw [weightedJet, fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) hdisc)]
      rfl
    exact hcond.aestronglyMeasurable isOpen_ball.measurableSet
  have hmeasDefect : AEStronglyMeasurable (polygonRawDiscDefect S ξ) S.measure := by
    have hder := hξ.continuous_fderiv (by simp)
    exact ((hS.2.2.1.continuousOn.mono hdisc).smul
      ((Complex.continuous_ofReal.comp_continuousOn (hder.continuousOn.clm_apply continuousOn_const)).sub
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (hder.continuousOn.clm_apply continuousOn_const))))).aestronglyMeasurable isOpen_ball.measurableSet
  have hTweighted (z : ℂ) (hz : z ∈ U) :
      polygonEndJet δ (ξ ∘ a.complexFun) z = g (z + (s : ℂ)) := by
    have hEq : ξ ∘ a.complexFun =ᶠ[𝓝 z] T := by
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw
      exact a.pushInteriorTest_comp T hw
    have hneg := ((mem_output_coordinateInterior_iff z).1 hz).1
    rw [polygonEndJet, hEq.self_of_nhds, hEq.fderiv_eq, ← polygonEndJet]
    exact polygonEndJet_weightedTranslate ((contDiff_polygonEndTestProfile.differentiable (by simp)).differentiableAt) hneg
  have hsupportW : support (weightedJet S d ξ) ⊆ W :=
    (support_weightedJet_subset_tsupport S d ξ).trans
      (hξsupp.trans (image_mono (fun z hz ↦ (hKcoords z hz).2.1)))
  have hnormUpper : eLpNorm (weightedJet S d ξ) p S.measure ≤ q := calc
    _ = eLpNorm (weightedJet S d ξ) p (S.measure.restrict W) :=
      (eLpNorm_restrict_eq_of_support_subset hmeasJet hsupportW).symm
    _ = eLpNorm (polygonEndJet δ (ξ ∘ a.complexFun)) p ν :=
      eLpNorm_weightedJet_end_eq D hS hC 0 ((hξ.differentiable (by simp)).differentiableOn) p hmeasJet.restrict
    _ = eLpNorm (g ∘ fun z : ℂ ↦ z + (s : ℂ)) p ν := by
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
      exact hTweighted z hz
    _ ≤ eLpNorm (g ∘ fun z : ℂ ↦ z + (s : ℂ)) p (volume : Measure ℂ) :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = q := eLpNorm_comp_measurePreserving hq.aestronglyMeasurable
      (measurePreserving_add_right (volume : Measure ℂ) (s : ℂ))
  let B := ball (polygonEndTestCentre - (s : ℂ)) (1 / 16)
  let f := polygonRawDiscDefect S ξ ∘ a.measurableEndMap
  let b : ℂ → ℝ := B.indicator (fun _ ↦ 1)
  have hBK : B ⊆ K := fun z hz ↦ (mem_closedBall.2 ((mem_ball.1 hz).le.trans (by norm_num)))
  have hBU : B ⊆ U := fun z hz ↦ (hKcoords z (hBK hz)).2.1
  have hBnorm : eLpNorm b p ν = m := by
    have hMs : MeasurableSet B := isOpen_ball.measurableSet
    have hνB : ν B = (volume : Measure ℂ) B := by
      change (volume.restrict U : Measure ℂ) B = _
      rw [Measure.restrict_apply hMs, inter_eq_left.mpr hBU]
    dsimp only [b]
    rw [eLpNorm_indicator_const hMs.nullMeasurableSet hp hpt, eNorm_one, one_mul, hνB]
    dsimp only [m, B]
    rw [Complex.volume_ball, Complex.volume_ball]
  have hPoint : ∀ᵐ z ∂ν, ‖b z‖ ≤ ‖(2 * ε) • f z‖ := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    by_cases hzB : z ∈ B
    · have hzT : z + (s : ℂ) ∈ ball polygonEndTestCentre (1 / 16) := by
        rw [mem_ball, norm_to_centre_shift]
        exact hzB
      have hscale := hR z.re (hKcoords z (hBK hzB)).1 z.im (hKcoords z (hBK hzB)).2.2
      have hrec : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by
        apply Complex.ext <;> simp
      rw [hrec] at hscale
      have htransverse : (weightedJet S d ξ (a.complexFun z)).2.2 = 1 := by
        rw [weightedJet_eq_polygonEndJet D hC 0 ((hξ.differentiable (by simp)).differentiableOn) hz,
          hTweighted z hz]
        exact fderiv_polygonEndTestProfile_imag hzT
      have h := abs_weightedJet_transverse_le_rawDiscDefect D hC 0 ξ hz
      change |(weightedJet S d ξ (a.complexFun z)).2.2| ≤
        2 * ‖deriv a.complexFun z‖ * ‖polygonRawDiscDefect S ξ (a.complexFun z)‖ at h
      rw [htransverse, abs_one] at h
      dsimp only [b, f]
      rw [indicator_of_mem hzB, Real.norm_eq_abs, abs_one, Function.comp_apply,
        a.measurableEndMap_eq hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ε)]
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num))
        (norm_nonneg _))
    · rw [show b z = 0 from indicator_of_notMem hzB _, norm_zero]
      exact norm_nonneg _
  have hNormLower : m ≤ ENNReal.ofReal (2 * ε) * eLpNorm f p ν := by
    have hScalar : ENNReal.ofReal (2 * ε) = ‖2 * ε‖ₑ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * ε)]
    rw [← hBnorm, hScalar, ← eLpNorm_const_smul]
    exact eLpNorm_mono_ae
      (measurable_const.indicator (show MeasurableSet B from isOpen_ball.measurableSet)).aestronglyMeasurable hPoint
  have hfNorm : eLpNorm f p ν ≤ C * q := calc
    _ = eLpNorm (polygonRawDiscDefect S ξ) p (S.measure.restrict W) :=
      eLpNorm_comp_measurePreserving hmeasDefect.restrict (measurePreserving_polygonEnd D hS hC 0)
    _ ≤ eLpNorm (polygonRawDiscDefect S ξ) p S.measure :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ C * eLpNorm (weightedJet S d ξ) p S.measure := hξBound
    _ ≤ _ := by gcongr
  have hBound : ENNReal.ofReal (2 * ε) * eLpNorm f p ν ≤ ENNReal.ofReal (2 * ε) * (C * q) := by
    gcongr
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCq)
    (hNormLower.trans hBound)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ε)] at h
  have heq : 2 * ε * (1 + (C * q).toReal) = m.toReal := by
    have hden : 0 < 1 + (C * q).toReal := by positivity
    dsimp only [ε]
    field_simp [hden.ne']
  nlinarith

end JainFirst.NativeInterface
