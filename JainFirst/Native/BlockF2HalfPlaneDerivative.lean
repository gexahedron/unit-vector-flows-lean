module

public import JainFirst.Native.BlockF2PlaneDerivative
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.HalfSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Boundary derivative estimate by Schwarz reflection

For a compactly supported smooth field fixed by an antilinear isometric
reflection along the real axis, a single whole-plane estimate controls the
derivative on the closed upper half-plane.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.Slice.Block

private abbrev upperHalf : Set ℂ := {z | 0 ≤ z.im}

private theorem measurableSet_upperHalf : MeasurableSet upperHalf :=
  measurableSet_le measurable_const Complex.measurable_im

private theorem ae_im_ne_zero : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 := by
  have h : {z : ℂ | 0 < z.im} =ᵐ[volume] {z : ℂ | 0 ≤ z.im} := by
    simpa [Complex.inner, neg_nonpos, neg_neg_iff_pos] using
      (setOf_inner_le_ae_eq_setOf_inner_lt (μ := volume) (neg_ne_zero.2 I_ne_zero) 0).symm
  filter_upwards [h] with z hz
  intro h0
  have hp : 0 < z.im := hz.mpr (by simp [h0])
  exact hp.ne' h0

private theorem dist_ofReal_re_le {x y : ℂ} (hx : 0 ≤ x.im) (hy : y.im < 0) :
    dist x (x.re : ℂ) ≤ dist x y := by
  have h : x - (x.re : ℂ) = (x.im : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [dist_eq_norm, dist_eq_norm, h, norm_mul, Complex.norm_real, norm_I, mul_one]
  calc |x.im| ≤ |(x - y).im| := by
        rw [Complex.sub_im, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
        linarith
    _ ≤ ‖x - y‖ := Complex.abs_im_le_norm _

variable {F : Type*} [NormedAddCommGroup F]

private theorem lipschitzWith_halfPlaneIte {f g : ℂ → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g)
    (hside : ∀ r : ℝ, f r = g r) :
    LipschitzWith (3 * K) (fun z : ℂ ↦ if 0 ≤ z.im then f z else g z) := by
  have hcross (x y : ℂ) (hx : 0 ≤ x.im) (hy : y.im < 0) :
      dist (f x) (g y) ≤ ((3 * K : ℝ≥0) : ℝ) * dist x y := by
    let r : ℂ := (x.re : ℂ)
    have hr : f r = g r := hside x.re
    have hxr : dist x r ≤ dist x y := dist_ofReal_re_le hx hy
    have hry : dist r y ≤ 2 * dist x y := by
      calc dist r y ≤ dist r x + dist x y := dist_triangle _ _ _
        _ ≤ 2 * dist x y := by rw [dist_comm r x]; linarith
    calc dist (f x) (g y) ≤ dist (f x) (f r) + dist (f r) (g y) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist x r + (K : ℝ) * dist r y := by
        exact add_le_add (hf.dist_le_mul x r) (hr ▸ hg.dist_le_mul r y)
      _ ≤ (K : ℝ) * dist x y + (K : ℝ) * (2 * dist x y) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hxr K.2)
          (mul_le_mul_of_nonneg_left hry K.2)
      _ = ((3 * K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  have hK : K ≤ 3 * K := by
    exact le_mul_of_one_le_left (by simp) (by norm_num)
  have hKreal : (K : ℝ) ≤ ((3 * K : ℝ≥0) : ℝ) := by exact_mod_cast hK
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  by_cases hx : 0 ≤ x.im <;> by_cases hy : 0 ≤ y.im <;> simp only [hx, hy, ite_true, ite_false]
  · exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hKreal dist_nonneg)
  · exact hcross x y hx (lt_of_not_ge hy)
  · simpa only [dist_comm] using hcross y x hy (lt_of_not_ge hx)
  · exact (hg.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hKreal dist_nonneg)

private theorem memLp_halfPlaneIte {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℂ → E}
    (hf : MemLp f p volume) (hg : MemLp g p volume) :
    MemLp (fun z ↦ if 0 ≤ z.im then f z else g z) p volume := by
  refine MemLp.ae_eq (Eventually.of_forall fun z ↦ ?_)
    ((hf.indicator measurableSet_upperHalf.nullMeasurableSet).add
      (hg.indicator measurableSet_upperHalf.compl.nullMeasurableSet))
  by_cases hz : 0 ≤ z.im <;> simp [upperHalf, hz]

private abbrev conjugationL : ℂ →L[ℝ] ℂ :=
  conjLIE.toContinuousLinearEquiv.toContinuousLinearMap

variable [NormedSpace ℂ F]

private theorem planeDbarRead_conj_comp (κ : F →L[ℝ] F)
    (hκ : ∀ v, κ (I • v) = -(I • κ v)) (D : ℂ →L[ℝ] F) :
    planeDbarRead F (κ.comp (D.comp conjugationL)) = κ (planeDbarRead F D) := by
  simp [conjugationL, Complex.conj_I, hκ]

private theorem isometry_of_norm (κ : F →L[ℝ] F) (hκ : ∀ v, ‖κ v‖ = ‖v‖) :
    Isometry κ :=
  Isometry.of_dist_eq fun x y ↦ by simpa [dist_eq_norm, map_sub] using hκ (x - y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℝ H]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The upper half-plane derivative bound for a transverse compact test whose real-axis
trace is fixed by an isometric, complex-antilinear reflection. -/
theorem exists_eLpNorm_fderiv_le_mul_upperHalfPlaneDbar {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (κ : H →L[ℝ] H) (u : ℂ → H),
      (∀ v, ‖κ v‖ = ‖v‖) → (∀ v, κ (I • v) = -(I • κ v)) →
      ContDiff ℝ 1 u → HasCompactSupport u → (∀ r : ℝ, κ (u r) = u r) →
      eLpNorm (fderiv ℝ u) p (volume.restrict {z : ℂ | 0 ≤ z.im}) ≤ (C : ℝ≥0∞) *
        eLpNorm (fun z ↦ planeDbarRead H (fderiv ℝ u z)) p
          (volume.restrict {z : ℂ | 0 ≤ z.im}) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_weakFDeriv_le_mul_planeDbar (F := H) hp hp_top
  refine ⟨C * 2, fun κ u hκnorm hκanti hu hc hboundary ↦ ?_⟩
  let uMinus : ℂ → H := fun z ↦ κ (u (conj z))
  let dPlus := fderiv ℝ u
  let dMinus : ℂ → ℂ →L[ℝ] H := fun z ↦ κ.comp ((dPlus (conj z)).comp conjugationL)
  let w : ℂ → H := fun z ↦ if 0 ≤ z.im then u z else uMinus z
  let D : ℂ → ℂ →L[ℝ] H := fun z ↦ if 0 ≤ z.im then dPlus z else dMinus z
  have hIso := isometry_of_norm κ hκnorm
  obtain ⟨K, hK⟩ := hu.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hKMinus : LipschitzWith K uMinus := by
    simpa [uMinus, Function.comp_def, Complex.conjLIE_apply] using
      hIso.lipschitzWith.comp (hK.comp conjLIE.isometry.lipschitzWith)
  have hL : LipschitzWith (3 * K) w :=
    lipschitzWith_halfPlaneIte hK hKMinus (fun r ↦ by simpa [uMinus] using (hboundary r).symm)
  have huMinus : HasCompactSupport uMinus := by
    simpa [uMinus, Function.comp_def, Complex.conjLIE_apply] using
      (hc.comp_homeomorph conjLIE.toHomeomorph).comp_left (g := κ) κ.map_zero
  have hwLp : MemLp w p volume :=
    memLp_halfPlaneIte (hu.continuous.memLp_of_hasCompactSupport hc)
      (hKMinus.continuous.memLp_of_hasCompactSupport huMinus)
  have hdPlusC : Continuous dPlus := hu.continuous_fderiv one_ne_zero
  have hdMinusC : Continuous dMinus :=
    continuous_const.clm_comp
      ((hdPlusC.comp conjLIE.continuous).clm_comp continuous_const)
  have hdPlusK : HasCompactSupport dPlus := hc.fderiv (𝕜 := ℝ)
  have hdMinusK : HasCompactSupport dMinus := by
    let A : (ℂ →L[ℝ] H) → (ℂ →L[ℝ] H) := fun L ↦ κ.comp (L.comp conjugationL)
    have hA : A 0 = 0 := by simp [A]
    simpa only [dMinus, A, Function.comp_def, LinearIsometryEquiv.coe_toHomeomorph,
      Complex.conjLIE_apply] using
      (hdPlusK.comp_homeomorph conjLIE.toHomeomorph).comp_left (g := A) hA
  have hDLp : MemLp D p volume :=
    memLp_halfPlaneIte (hdPlusC.memLp_of_hasCompactSupport hdPlusK)
      (hdMinusC.memLp_of_hasCompactSupport hdMinusK)
  have hClassical (z : ℂ) : HasFDerivAt u (dPlus z) z :=
    (hu.differentiable one_ne_zero z).hasFDerivAt
  have hClassicalMinus (z : ℂ) : HasFDerivAt uMinus (dMinus z) z :=
    κ.hasFDerivAt.comp z ((hClassical (conj z)).comp z conjugationL.hasFDerivAt)
  have hWeak : HasWeakFDerivOn volume ⊤ w D := by
    apply hL.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn
    filter_upwards [ae_im_ne_zero] with z hz _
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hn : ∀ᶠ q : ℂ in 𝓝 z, q.im < 0 :=
        (isOpen_lt continuous_im continuous_const).mem_nhds hneg
      rw [show D z = dMinus z by simp [D, not_le.mpr hneg]]
      apply (hClassicalMinus z).congr_of_eventuallyEq
      filter_upwards [hn] with q hq using ite_eq_right (not_le.mpr hq)
    · have hn : ∀ᶠ q : ℂ in 𝓝 z, 0 < q.im :=
        (isOpen_lt continuous_const continuous_im).mem_nhds hpos
      rw [show D z = dPlus z by simp [D, hpos.le]]
      apply (hClassical z).congr_of_eventuallyEq
      filter_upwards [hn] with q hq using ite_eq_left hq.le
  let g : ℂ → H := fun z ↦ planeDbarRead H (dPlus z)
  let gUpper : ℂ → H := upperHalf.indicator g
  have hg : AEStronglyMeasurable gUpper volume :=
    ((planeDbarRead H).continuous.comp hdPlusC).aestronglyMeasurable.indicator
      measurableSet_upperHalf
  have hgComp : AEStronglyMeasurable (fun z ↦ gUpper (conj z)) volume :=
    hg.comp_measurePreserving conjLIE.measurePreserving
  have hdom (z : ℂ) : ‖planeDbarRead H (D z)‖ ≤ ‖gUpper z‖ + ‖gUpper (conj z)‖ := by
    by_cases hz : 0 ≤ z.im
    · simp only [D, hz, ite_true, gUpper, indicator_of_mem (show z ∈ upperHalf from hz), g]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hcz : conj z ∈ upperHalf := by simpa [upperHalf] using (lt_of_not_ge hz).le
      simp only [D, hz, ite_false, dMinus, planeDbarRead_conj_comp κ hκanti, hκnorm,
        gUpper, indicator_of_mem hcz, g]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hDUpper : D =ᵐ[volume.restrict upperHalf] dPlus := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalf] with z hz
    exact ite_eq_left hz
  have hDbarLe : eLpNorm (fun z ↦ planeDbarRead H (D z)) p volume ≤
      2 * eLpNorm g p (volume.restrict upperHalf) := by
    have ha := ((planeDbarRead H).continuous.comp_aestronglyMeasurable hDLp.aestronglyMeasurable)
    refine (eLpNorm_mono_real ha hdom).trans ?_
    have hsum := eLpNorm_add_le (f := fun z ↦ ‖gUpper z‖)
      (g := fun z ↦ ‖gUpper (conj z)‖) (μ := volume) hp.le
    have hCompNorm : eLpNorm (fun z ↦ gUpper (conj z)) p volume = eLpNorm gUpper p volume := by
      have hpres : MeasurePreserving (starRingEnd ℂ) volume volume := by
        rw [← (funext Complex.conjLIE_apply : (conjLIE : ℂ → ℂ) = starRingEnd ℂ)]
        exact conjLIE.measurePreserving
      change eLpNorm (gUpper ∘ starRingEnd ℂ) p volume = _
      exact eLpNorm_comp_measurePreserving hg hpres
    rw [eLpNorm_norm _ hg, eLpNorm_norm _ hgComp, hCompNorm,
      show eLpNorm gUpper p volume = eLpNorm g p (volume.restrict upperHalf) from
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_upperHalf.nullMeasurableSet,
      ← two_mul] at hsum
    exact hsum
  calc eLpNorm (fderiv ℝ u) p (volume.restrict upperHalf)
      = eLpNorm D p (volume.restrict upperHalf) := (eLpNorm_congr_ae hDUpper).symm
    _ ≤ eLpNorm D p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ (C : ℝ≥0∞) * eLpNorm (fun z ↦ planeDbarRead H (D z)) p volume :=
      hC w D hwLp hDLp hWeak
    _ ≤ ((C * 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm g p (volume.restrict upperHalf) := by
      push_cast
      rw [mul_assoc]
      gcongr

end JainFirst.Native.Slice.Block
