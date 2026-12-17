module

public import JainFirst.Pairwise.PlaneHandleEndSets

/-! A single proper smooth parametrization of the outgoing fibre. -/

public noncomputable section

open Function Manifold Set TopologicalSpace Topology TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue SphereCylinder

local notation "ν" => horizontalTraceRotation
local notation "κ" => (2 * Complex.im ν)
local notation "B" => (heightDomain × Circle)
local notation "IAnn" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 1)

private theorem scale_pos : 0 < κ := mul_pos (by norm_num) horizontalTraceRotation_im_pos

private theorem scale_mul_div (d : ℝ) : κ * (d / κ) = d := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ scale_pos.ne']

private theorem scale_radius_small {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    κ * R < 1 / 2 := by
  have hn := horizontalTraceRotation_normSq
  rw [Complex.normSq_eq_norm_sq] at hn
  have hn' : ‖ν‖ = 1 := by nlinarith [norm_nonneg ν]
  have hi : (ν).im ≤ 1 := (le_abs_self _).trans ((Complex.abs_im_le_norm ν).trans_eq hn')
  have hm := mul_le_mul_of_nonneg_right hi hR.le
  nlinarith

/-- The rounded positive part of the unwrapped coordinate. -/
@[expose] public def arcPositivePart (R d : ℝ) : ℝ := (d + κ * scaled R (d / κ)) / 2

private theorem contDiff_arcPositivePart (R : ℝ) : ContDiff ℝ ∞ (arcPositivePart R) :=
  (contDiff_id.add (contDiff_const.mul
    ((contDiff_scaled R).comp (contDiff_id.div_const κ)))).div_const 2

private theorem arcPositivePart_of_pos {R d : ℝ} (hR : 0 < R) (hd : κ * R ≤ d) :
    arcPositivePart R d = d := by
  have h := (le_div_iff₀ scale_pos).2 (by simpa only [mul_comm] using hd)
  rw [arcPositivePart, scaled_eq_abs_of_radius_le hR (h.trans (le_abs_self _)),
    abs_of_nonneg (hR.le.trans h), scale_mul_div]
  ring

private theorem arcPositivePart_of_neg {R d : ℝ} (hR : 0 < R) (hd : d ≤ -(κ * R)) :
    arcPositivePart R d = 0 := by
  have h : d / κ ≤ -R := (div_le_iff₀ scale_pos).2 (by simpa only [neg_mul, mul_comm] using hd)
  have he : R ≤ |d / κ| := (show R ≤ -(d / κ) by linarith).trans (neg_le_abs _)
  rw [arcPositivePart, scaled_eq_abs_of_radius_le hR he, abs_of_nonpos (by linarith),
    mul_neg, scale_mul_div]
  ring

private theorem arcPositivePart_step {R d e : ℝ} (hR : 0 < R) (hde : d ≤ e) :
    0 ≤ arcPositivePart R e - arcPositivePart R d ∧
      arcPositivePart R e - arcPositivePart R d ≤ e - d := by
  have h := (scaled_lipschitz R hR).dist_le_mul (e / κ) (d / κ)
  have hdiv : d / κ ≤ e / κ := div_le_div_of_nonneg_right hde scale_pos.le
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hdiv)] at h
  have hb : |κ * (scaled R (e / κ) - scaled R (d / κ))| ≤ e - d := by
    calc
      _ = κ * |scaled R (e / κ) - scaled R (d / κ)| := by
        rw [abs_mul, abs_of_pos scale_pos]
      _ ≤ κ * (e / κ - d / κ) := mul_le_mul_of_nonneg_left h scale_pos.le
      _ = _ := by rw [mul_sub, scale_mul_div, scale_mul_div]
  have he := abs_le.mp hb
  unfold arcPositivePart
  constructor <;> nlinarith [he.1, he.2]

@[expose] public def arcLongitudeCoordinate (R d : ℝ) : ℝ :=
  arcPositivePart R d - arcPositivePart R (d - Real.pi)

@[expose] public def arcHeightCoordinate (R d : ℝ) : ℝ := d - arcLongitudeCoordinate R d

private theorem contDiff_arcLongitudeCoordinate (R : ℝ) : ContDiff ℝ ∞ (arcLongitudeCoordinate R) :=
  (contDiff_arcPositivePart R).sub ((contDiff_arcPositivePart R).comp (contDiff_id.sub contDiff_const))

private theorem contDiff_arcHeightCoordinate (R : ℝ) : ContDiff ℝ ∞ (arcHeightCoordinate R) :=
  contDiff_id.sub (contDiff_arcLongitudeCoordinate R)

private theorem arcLongitudeCoordinate_bounds {R : ℝ} (hR : 0 < R) (d : ℝ) :
    arcLongitudeCoordinate R d ∈ Icc 0 Real.pi := by
  have h := arcPositivePart_step hR (sub_le_self d Real.pi_pos.le)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

private theorem arcHeightCoordinate_monotone {R : ℝ} (hR : 0 < R) :
    Monotone (arcHeightCoordinate R) := by
  intro d e hde
  have h₁ := (arcPositivePart_step hR hde).2
  have h₂ := (arcPositivePart_step hR (sub_le_sub_right hde Real.pi)).1
  unfold arcHeightCoordinate arcLongitudeCoordinate
  linarith

private theorem arcHeightCoordinate_lower {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d ≤ -1) : arcHeightCoordinate R d = d := by
  unfold arcHeightCoordinate arcLongitudeCoordinate
  rw [arcPositivePart_of_neg hR (d := d) (by linarith [scale_radius_small hR hsmall]),
    arcPositivePart_of_neg hR (d := d - Real.pi) (by linarith [scale_radius_small hR hsmall, Real.pi_pos])]
  ring

private theorem arcHeightCoordinate_upper {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : Real.pi + 1 ≤ d) : arcHeightCoordinate R d = d - Real.pi := by
  unfold arcHeightCoordinate arcLongitudeCoordinate
  rw [arcPositivePart_of_pos hR (d := d) (by linarith [scale_radius_small hR hsmall, Real.pi_pos]),
    arcPositivePart_of_pos hR (d := d - Real.pi) (by linarith [scale_radius_small hR hsmall])]
  ring

/-- The open interval between the two removed poles of the smoothed section. -/
@[expose] def smoothedSurgeryArcSource : Opens ℝ := ⟨Ioo (-2 : ℝ) (Real.pi + 2), isOpen_Ioo⟩

private theorem arcHeightCoordinate_mem {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d ∈ Ioo (-2 : ℝ) (Real.pi + 2)) : arcHeightCoordinate R d / 2 ∈ heightDomain := by
  change -1 < arcHeightCoordinate R d / 2 ∧ arcHeightCoordinate R d / 2 < 1
  constructor
  · by_cases h : d ≤ -1
    · rw [arcHeightCoordinate_lower hR hsmall h]
      linarith [hd.1]
    · have h' := arcHeightCoordinate_monotone hR (le_of_not_ge h)
      rw [arcHeightCoordinate_lower hR hsmall (d := -1) le_rfl] at h'
      linarith
  · by_cases h : Real.pi + 1 ≤ d
    · rw [arcHeightCoordinate_upper hR hsmall h]
      linarith [hd.2]
    · have h' := arcHeightCoordinate_monotone hR (le_of_not_ge h)
      rw [arcHeightCoordinate_upper hR hsmall (d := Real.pi + 1) le_rfl] at h'
      linarith

private theorem arcLongitude_of_left {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d ≤ Real.pi / 2) : arcLongitudeCoordinate R d = arcPositivePart R d := by
  unfold arcLongitudeCoordinate
  rw [arcPositivePart_of_neg hR (d := d - Real.pi)
    (by linarith [scale_radius_small hR hsmall, Real.two_le_pi]), sub_zero]

private theorem arcLongitude_of_right {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : Real.pi / 2 ≤ d) : arcLongitudeCoordinate R d = d - arcPositivePart R (d - Real.pi) := by
  unfold arcLongitudeCoordinate
  rw [arcPositivePart_of_pos hR (d := d) (by linarith [scale_radius_small hR hsmall, Real.two_le_pi])]

private theorem arcLongitude_lt_half_pi {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d < Real.pi / 2) : arcLongitudeCoordinate R d < Real.pi / 2 := by
  rw [arcLongitude_of_left hR hsmall hd.le]
  by_cases h : d ≤ 1 / 2
  · have hb := (arcPositivePart_step hR h).1
    rw [arcPositivePart_of_pos hR (scale_radius_small hR hsmall).le] at hb
    linarith [Real.two_le_pi]
  · rwa [arcPositivePart_of_pos hR ((scale_radius_small hR hsmall).le.trans (le_of_not_ge h))]

private theorem half_pi_lt_arcLongitude {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : Real.pi / 2 < d) : Real.pi / 2 < arcLongitudeCoordinate R d := by
  rw [arcLongitude_of_right hR hsmall hd.le]
  by_cases h : d - Real.pi ≤ -(1 / 2)
  · rwa [arcPositivePart_of_neg hR (by linarith [scale_radius_small hR hsmall]), sub_zero]
  · have hb := (arcPositivePart_step hR (le_of_not_ge h)).2
    rw [arcPositivePart_of_neg hR (d := -(1 / 2)) (by linarith [scale_radius_small hR hsmall])] at hb
    linarith [Real.two_le_pi]

private theorem arcLongitude_midpoint {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    arcLongitudeCoordinate R (Real.pi / 2) = Real.pi / 2 := by
  rw [arcLongitude_of_left hR hsmall le_rfl,
    arcPositivePart_of_pos hR (d := Real.pi / 2)
      (by linarith [scale_radius_small hR hsmall, Real.two_le_pi])]

private theorem height_neg_of_longitude_zero {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : arcLongitudeCoordinate R d = 0) : arcHeightCoordinate R d < 0 := by
  have hleft : d ≤ Real.pi / 2 := by
    by_contra! h
    linarith [half_pi_lt_arcLongitude hR hsmall h, Real.pi_pos]
  have hp := arcLongitude_of_left hR hsmall hleft
  unfold arcPositivePart at hp
  unfold arcHeightCoordinate
  rw [hd, sub_zero]
  linarith [mul_pos scale_pos (scaled_pos hR (d / κ))]

private theorem height_pos_of_longitude_pi {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : arcLongitudeCoordinate R d = Real.pi) : 0 < arcHeightCoordinate R d := by
  have hright : Real.pi / 2 ≤ d := by
    by_contra! h
    linarith [arcLongitude_lt_half_pi hR hsmall h, Real.pi_pos]
  have hp := arcLongitude_of_right hR hsmall hright
  unfold arcPositivePart at hp
  unfold arcHeightCoordinate
  rw [hd]
  linarith [mul_pos scale_pos (scaled_pos hR ((d - Real.pi) / κ))]

private theorem longitude_eq_or_endpoints {x y : ℝ} (hx : x ∈ Icc 0 Real.pi)
    (hy : y ∈ Icc 0 Real.pi) (h : Circle.exp (Real.pi + 2 * x) = Circle.exp (Real.pi + 2 * y)) :
    x = y ∨ (x = 0 ∧ y = Real.pi) ∨ (x = Real.pi ∧ y = 0) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hl : (-1 : ℝ) ≤ (m : ℝ) := by
    by_contra! hl
    have hh := mul_lt_mul_of_pos_right hl (by positivity : 0 < 2 * Real.pi)
    linarith [hx.1, hy.2]
  have hu : (m : ℝ) ≤ 1 := by
    by_contra! hu
    have hh := mul_lt_mul_of_pos_right hu (by positivity : 0 < 2 * Real.pi)
    linarith [hx.2, hy.1]
  have hl' : -1 ≤ m := by exact_mod_cast hl
  have hu' : m ≤ 1 := by exact_mod_cast hu
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
  · norm_num at hm
    exact Or.inr (Or.inl ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩)
  · norm_num at hm
    exact Or.inl (by linarith)
  · norm_num at hm
    exact Or.inr (Or.inr ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩)

private def rawSurgeryArc (R d : ℝ) : ℝ × Circle :=
  (arcHeightCoordinate R d / 2, Circle.exp (Real.pi + 2 * arcLongitudeCoordinate R d))

private theorem continuous_rawSurgeryArc (R : ℝ) : Continuous (rawSurgeryArc R) :=
  ((contDiff_arcHeightCoordinate R).continuous.div_const 2).prodMk
    (Circle.exp.continuous.comp (continuous_const.add
      (continuous_const.mul (contDiff_arcLongitudeCoordinate R).continuous)))

private theorem rawSurgeryArc_injective {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    Injective (rawSurgeryArc R) := by
  intro d e he
  have hheight : arcHeightCoordinate R d / 2 = arcHeightCoordinate R e / 2 := congrArg Prod.fst he
  rcases longitude_eq_or_endpoints (arcLongitudeCoordinate_bounds hR d)
      (arcLongitudeCoordinate_bounds hR e) (congrArg Prod.snd he) with h | h | h
  · unfold arcHeightCoordinate at hheight
    linarith
  · linarith [height_neg_of_longitude_zero hR hsmall h.1, height_pos_of_longitude_pi hR hsmall h.2]
  · linarith [height_pos_of_longitude_pi hR hsmall h.1, height_neg_of_longitude_zero hR hsmall h.2]

private def surgeryArcAngleCoordinates {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (d : smoothedSurgeryArcSource) : heightDomain × ℝ :=
  (⟨arcHeightCoordinate R d / 2, arcHeightCoordinate_mem hR hsmall d.property⟩,
    Real.pi + 2 * arcLongitudeCoordinate R d)

/-- The outgoing spatial curve, with the longitude unwrapped once around the equator. -/
def smoothedSurgeryArcParametrization {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (d : smoothedSurgeryArcSource) : B :=
  Prod.map id Circle.exp (surgeryArcAngleCoordinates hR hsmall d)

private theorem arc_isClosedEmbedding {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    IsClosedEmbedding (smoothedSurgeryArcParametrization hR hsmall) := by
  let C := Icc (-2 : ℝ) (Real.pi + 2)
  let : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : C → ℝ × Circle := rawSurgeryArc R ∘ Subtype.val
  have hf : IsClosedEmbedding f :=
    ((continuous_rawSurgeryArc R).comp continuous_subtype_val).isClosedEmbedding
      ((rawSurgeryArc_injective hR hsmall).comp Subtype.val_injective)
  let e : smoothedSurgeryArcSource → C :=
    fun d ↦ ⟨d.val, d.property.1.le, d.property.2.le⟩
  have he : IsEmbedding e := IsEmbedding.subtypeVal.of_comp_iff.mp
    (show IsEmbedding ((Subtype.val : C → ℝ) ∘ e) from IsEmbedding.subtypeVal)
  let j : B → ℝ × Circle := Prod.map Subtype.val id
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have hjf : IsEmbedding (j ∘ smoothedSurgeryArcParametrization hR hsmall) :=
    hf.isEmbedding.comp he
  refine ⟨hj.of_comp_iff.mp hjf, ?_⟩
  have hrange : range (smoothedSurgeryArcParametrization hR hsmall) = j ⁻¹' range f := by
    ext p
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨e d, rfl⟩
    · rintro ⟨d, hd⟩
      have hh : arcHeightCoordinate R d.val / 2 = (p.1 : ℝ) := congrArg Prod.fst hd
      have h₁ : -2 < d.val := by
        refine lt_of_le_of_ne d.property.1 ?_
        intro h
        rw [← h, arcHeightCoordinate_lower hR hsmall (by norm_num)] at hh
        linarith [p.1.property.1]
      have h₂ : d.val < Real.pi + 2 := by
        refine lt_of_le_of_ne d.property.2 ?_
        intro h
        rw [h, arcHeightCoordinate_upper hR hsmall (by linarith)] at hh
        linarith [p.1.property.2]
      exact ⟨⟨d.val, h₁, h₂⟩, hj.injective hd⟩
  rw [hrange]
  exact hf.isClosed_range.preimage hj.continuous

/-- The global parameter gives one smooth embedding in the annulus. -/
theorem smoothedSurgeryArcParametrization_isSmoothEmbedding {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    IsSmoothEmbedding 𝓘(ℝ) IAnn ∞ (smoothedSurgeryArcParametrization hR hsmall) := by
  let f := surgeryArcAngleCoordinates hR hsmall
  let c : heightDomain × ℝ → B := Prod.map id Circle.exp
  let read : heightDomain × ℝ → ℝ := fun p ↦ 2 * (p.1 : ℝ) + (p.2 - Real.pi) / 2
  have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun d : smoothedSurgeryArcSource ↦ (f d).1) := by
    apply (_root_.ContMDiff.subtypeVal_comp_iff heightDomain _).mp
    exact ((contDiff_arcHeightCoordinate R).div_const 2).contMDiff.comp contMDiff_subtype_val
  have ht : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun d : smoothedSurgeryArcSource ↦ (f d).2) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_arcLongitudeCoordinate R))).contMDiff.comp
      contMDiff_subtype_val
  have hf : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ f := hh.prodMk ht
  have hr : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ read :=
    (contMDiff_const.mul (contMDiff_subtype_val.comp contMDiff_fst)).add
      ((contMDiff_snd.sub contMDiff_const).div_const 2)
  have hleft : read ∘ f = (Subtype.val : smoothedSurgeryArcSource → ℝ) := by
    funext d
    change 2 * (arcHeightCoordinate R d / 2) +
      (Real.pi + 2 * arcLongitudeCoordinate R d - Real.pi) / 2 = (d : ℝ)
    unfold arcHeightCoordinate
    ring
  have hc : IsLocalDiffeomorph (𝓘(ℝ).prod 𝓘(ℝ)) IAnn ∞ c :=
    (Diffeomorph.refl 𝓘(ℝ) heightDomain ∞).isLocalDiffeomorph.prodMap circleExp_isLocalDiffeomorph
  refine ⟨(hc.contMDiff.comp hf).isImmersion_of_injective_mfderiv (by simp) ?_,
    (arc_isClosedEmbedding hR hsmall).isEmbedding⟩
  intro d
  have hinj : Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) f d) := by
    have hcomp := mfderiv_comp d (hr.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [hleft] at hcomp
    intro v w h
    have hv := isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ)) (n := ∞)
      (U := smoothedSurgeryArcSource) d
    apply (hv.mfderivToContinuousLinearEquiv (by simp)).injective
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : smoothedSurgeryArcSource → ℝ) d v =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : smoothedSurgeryArcSource → ℝ) d w
    rw [hcomp]
    exact congrArg (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) read (f d)) h
  change Injective (mfderiv 𝓘(ℝ) IAnn (c ∘ f) d)
  rw [mfderiv_comp d (hc.contMDiff.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  exact ((hc (f d)).mfderivToContinuousLinearEquiv (by simp)).injective.comp hinj

/-- Properness follows from the compact extension with its endpoint heights at the poles. -/
theorem smoothedSurgeryArcParametrization_isProperMap {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    IsProperMap (smoothedSurgeryArcParametrization hR hsmall) :=
  (arc_isClosedEmbedding hR hsmall).isProperMap

private theorem fibreArc_coordinates (R σ t : ℝ) :
    horizontalHandleFibreArc R σ t =
      (⟨Complex.im ν * (t - σ * scaled R t), Complex.im ν * (t + σ * scaled R t)⟩ : ℂ) := by
  unfold horizontalHandleFibreArc
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    rw [horizontalTraceRotation_re] <;> ring

private theorem fibreArc_sum (R σ t : ℝ) :
    (horizontalHandleFibreArc R σ t).re + (horizontalHandleFibreArc R σ t).im = κ * t := by
  rw [fibreArc_coordinates]
  ring

private theorem fibreArc_quadrants {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (0 ≤ (horizontalHandleFibreArc R (-1) t).re ∧
      (horizontalHandleFibreArc R (-1) t).im ≤ 0) ∧
    ((horizontalHandleFibreArc R 1 t).re ≤ 0 ∧
      0 ≤ (horizontalHandleFibreArc R 1 t).im) := by
  have ht := abs_le.mp (abs_le_scaled hR t)
  rw [fibreArc_coordinates, fibreArc_coordinates]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact mul_nonneg horizontalTraceRotation_im_pos.le (by linarith [ht.1])
  · exact mul_nonpos_of_nonneg_of_nonpos horizontalTraceRotation_im_pos.le (by linarith [ht.2])
  · exact mul_nonpos_of_nonneg_of_nonpos horizontalTraceRotation_im_pos.le (by linarith [ht.2])
  · exact mul_nonneg horizontalTraceRotation_im_pos.le (by linarith [ht.1])

private theorem left_branch_coordinates {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : d ≤ Real.pi / 2) :
    let w := horizontalHandleFibreArc R (-1) (d / κ)
    w.re = arcLongitudeCoordinate R d ∧ w.im = arcHeightCoordinate R d := by
  dsimp only
  rw [fibreArc_coordinates, arcHeightCoordinate, arcLongitude_of_left hR hsmall hd, arcPositivePart]
  have h := scale_mul_div d
  constructor <;> nlinarith

private theorem right_branch_coordinates {R d : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (hd : Real.pi / 2 ≤ d) :
    let w := horizontalHandleFibreArc R 1 ((d - Real.pi) / κ)
    w.re = arcLongitudeCoordinate R d - Real.pi ∧ w.im = arcHeightCoordinate R d := by
  dsimp only
  rw [fibreArc_coordinates, arcHeightCoordinate, arcLongitude_of_right hR hsmall hd, arcPositivePart]
  have h := scale_mul_div (d - Real.pi)
  constructor <;> nlinarith

private theorem annulusChart_eq_parametrization {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (d : smoothedSurgeryArcSource) (z : annulusChartDomain)
    (hH : z.val.2.im = arcHeightCoordinate R d)
    (hX : z.val.2.re = arcLongitudeCoordinate R d ∨
      z.val.2.re = arcLongitudeCoordinate R d - Real.pi) :
    (annulusChart z).2 = smoothedSurgeryArcParametrization hR hsmall d := by
  apply Prod.ext
  · apply Subtype.ext
    change z.val.2.im / 2 = arcHeightCoordinate R d / 2
    rw [hH]
  · change Circle.exp (Real.pi + 2 * z.val.2.re) = Circle.exp (Real.pi + 2 * arcLongitudeCoordinate R d)
    rcases hX with hx | hx
    · rw [hx]
    · rw [hx, show Real.pi + 2 * (arcLongitudeCoordinate R d - Real.pi) =
          (Real.pi + 2 * arcLongitudeCoordinate R d) - 2 * Real.pi by ring, Circle.exp_sub_two_pi]

private theorem parametrization_mem_local_of_coordinates {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (d : smoothedSurgeryArcSource) (σ t : ℝ) (hσ : σ ^ 2 = 1)
    (hr : |(horizontalHandleFibreArc R σ t).re| < Real.pi / 2)
    (hH : (horizontalHandleFibreArc R σ t).im = arcHeightCoordinate R d)
    (hX : (horizontalHandleFibreArc R σ t).re = arcLongitudeCoordinate R d ∨
      (horizontalHandleFibreArc R σ t).re = arcLongitudeCoordinate R d - Real.pi) :
    smoothedSurgeryArcParametrization hR hsmall d ∈ localSmoothedSurgeryArc R := by
  have hh : -1 < arcHeightCoordinate R d / 2 ∧ arcHeightCoordinate R d / 2 < 1 :=
    arcHeightCoordinate_mem hR hsmall d.property
  let z : annulusChartDomain := ⟨(0, horizontalHandleFibreArc R σ t),
    ⟨abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩, hr⟩⟩
  rw [← annulusChart_eq_parametrization hR hsmall d z hH hX]
  exact (annulusChart_mem_localSmoothedSurgeryArc_iff R z).mpr ⟨σ, t, hσ, rfl⟩

private theorem mid_parameter_value {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2)
    (d : smoothedSurgeryArcSource) (hd : d.val = Real.pi / 2) :
    smoothedSurgeryArcParametrization hR hsmall d = surgeryEquator 1 := by
  apply Prod.ext
  · apply Subtype.ext
    change arcHeightCoordinate R d.val / 2 = 0
    rw [hd, arcHeightCoordinate, arcLongitude_midpoint hR hsmall, sub_self, zero_div]
  · change Circle.exp (Real.pi + 2 * arcLongitudeCoordinate R d.val) = 1
    rw [hd, arcLongitude_midpoint hR hsmall, show Real.pi + 2 * (Real.pi / 2) = 2 * Real.pi by ring,
      Circle.exp_two_pi]

private theorem mem_range_parametrization_of_mem_local {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) {p : B} (hp : p ∈ localSmoothedSurgeryArc R) :
    p ∈ range (smoothedSurgeryArcParametrization hR hsmall) := by
  rcases hp with ⟨z, ⟨σ, t, hσ, hw⟩, rfl⟩
  have hh := abs_lt.mp z.property.1
  have hx := abs_lt.mp z.property.2
  have hs : z.val.2.re + z.val.2.im = κ * t := by rw [hw, fibreArc_sum]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · have hq := (fibreArc_quadrants hR t).2
    rw [← hw] at hq
    let d : smoothedSurgeryArcSource := ⟨Real.pi + z.val.2.re + z.val.2.im, by
      change -2 < Real.pi + z.val.2.re + z.val.2.im ∧
        Real.pi + z.val.2.re + z.val.2.im < Real.pi + 2
      constructor <;> linarith [hx.1, hh.2, hq.1, hq.2, Real.pi_pos]⟩
    have hd : Real.pi / 2 ≤ (d : ℝ) := by
      change Real.pi / 2 ≤ Real.pi + z.val.2.re + z.val.2.im
      linarith [hx.1, hq.2]
    have ht : ((d : ℝ) - Real.pi) / κ = t := by
      apply (div_eq_iff scale_pos.ne').2
      change Real.pi + z.val.2.re + z.val.2.im - Real.pi = t * κ
      rw [mul_comm t]
      linarith
    have h := right_branch_coordinates hR hsmall hd
    change (horizontalHandleFibreArc R 1 (((d : ℝ) - Real.pi) / κ)).re =
        arcLongitudeCoordinate R d - Real.pi ∧
      (horizontalHandleFibreArc R 1 (((d : ℝ) - Real.pi) / κ)).im = arcHeightCoordinate R d at h
    rw [ht, ← hw] at h
    exact ⟨d, (annulusChart_eq_parametrization hR hsmall d z h.2 (Or.inr h.1)).symm⟩
  · have hq := (fibreArc_quadrants hR t).1
    rw [← hw] at hq
    let d : smoothedSurgeryArcSource := ⟨z.val.2.re + z.val.2.im, by
      change -2 < z.val.2.re + z.val.2.im ∧ z.val.2.re + z.val.2.im < Real.pi + 2
      constructor <;> linarith [hx.2, hh.1, hq.1, hq.2, Real.pi_pos]⟩
    have hd : (d : ℝ) ≤ Real.pi / 2 := by
      change z.val.2.re + z.val.2.im ≤ Real.pi / 2
      linarith [hx.2, hq.2]
    have ht : (d : ℝ) / κ = t := (div_eq_iff scale_pos.ne').2
      (by simpa only [mul_comm] using hs)
    have h := left_branch_coordinates hR hsmall hd
    change (horizontalHandleFibreArc R (-1) ((d : ℝ) / κ)).re =
        arcLongitudeCoordinate R d ∧
      (horizontalHandleFibreArc R (-1) ((d : ℝ) / κ)).im = arcHeightCoordinate R d at h
    rw [ht, ← hw] at h
    exact ⟨d, (annulusChart_eq_parametrization hR hsmall d z h.2 (Or.inl h.1)).symm⟩

private theorem meridian_chart_preimage (h : heightDomain) :
    ∃ z : annulusChartDomain, (annulusChart z).2 = surgeryMeridian h := by
  let w : ℂ := ⟨0, 2 * (h : ℝ)⟩
  have hw : (0, w) ∈ annulusChartDomain := by
    change |2 * (h : ℝ)| < 2 ∧ |(0 : ℝ)| < Real.pi / 2
    exact ⟨abs_lt.mpr ⟨by linarith [h.property.1], by linarith [h.property.2]⟩,
      by rw [abs_zero]; positivity⟩
  let z : annulusChartDomain := ⟨(0, w), hw⟩
  refine ⟨z, Prod.ext (Subtype.ext ?_) ((meridian_annulusChart_iff z).mpr rfl)⟩
  change 2 * (h : ℝ) / 2 = (h : ℝ)
  ring

/-- The single parametrization traverses the two rounded chart branches and their true exterior. -/
theorem range_smoothedSurgeryArcParametrization {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    range (smoothedSurgeryArcParametrization hR hsmall) = smoothedSurgeryArc R := by
  ext p
  constructor
  · rintro ⟨d, rfl⟩
    have hX := arcLongitudeCoordinate_bounds hR (d : ℝ)
    rcases lt_trichotomy (d : ℝ) (Real.pi / 2) with hd | hd | hd
    · have h := left_branch_coordinates hR hsmall hd.le
      apply Or.inl
      refine parametrization_mem_local_of_coordinates hR hsmall d (-1) ((d : ℝ) / κ)
        (by norm_num) ?_ h.2 (Or.inl h.1)
      rw [h.1]
      exact abs_lt.mpr ⟨by linarith [hX.1, Real.pi_pos], arcLongitude_lt_half_pi hR hsmall hd⟩
    · rw [mid_parameter_value hR hsmall d hd]
      exact Or.inr ⟨Or.inl (mem_range_self 1), surgeryEquator_one_not_mem_planeHandleCore⟩
    · have h := right_branch_coordinates hR hsmall hd.le
      apply Or.inl
      refine parametrization_mem_local_of_coordinates hR hsmall d 1 (((d : ℝ) - Real.pi) / κ)
        (by norm_num) ?_ h.2 (Or.inr h.1)
      rw [h.1]
      have hlt := half_pi_lt_arcLongitude hR hsmall hd
      exact abs_lt.mpr ⟨by linarith, by linarith [hX.2, Real.pi_pos]⟩
  · have hChart (z : annulusChartDomain) (hz : (annulusChart z).2 ∈ smoothedSurgeryArc R) :
        (annulusChart z).2 ∈ range (smoothedSurgeryArcParametrization hR hsmall) :=
      mem_range_parametrization_of_mem_local hR hsmall
        ((annulusChart_mem_localSmoothedSurgeryArc_iff R z).mpr
          ((annulusChart_mem_smoothedSurgeryArc_iff hR hsmall z).mp hz))
    rintro (h | ⟨h, hk⟩)
    · exact mem_range_parametrization_of_mem_local hR hsmall h
    · rcases h with ⟨c, rfl⟩ | ⟨h, rfl⟩
      · by_cases hc : c = 1
        · subst c
          let d : smoothedSurgeryArcSource := ⟨Real.pi / 2, by
            change -2 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi + 2
            constructor <;> linarith [Real.pi_pos]⟩
          exact ⟨d, mid_parameter_value hR hsmall d rfl⟩
        · obtain ⟨z, _, he⟩ := annulusChart_equator_preimage c hc
          rw [← he]
          exact hChart z (he.symm ▸ (Or.inr ⟨Or.inl (mem_range_self c), hk⟩ :
            surgeryEquator c ∈ smoothedSurgeryArc R))
      · obtain ⟨z, he⟩ := meridian_chart_preimage h
        rw [← he]
        exact hChart z (he.symm ▸ (Or.inr ⟨Or.inr (mem_range_self h), hk⟩ :
          surgeryMeridian h ∈ smoothedSurgeryArc R))

/-- The actual outgoing smoothing is the range of one proper smooth embedded arc. -/
theorem smoothedSurgeryArc_isProperSmoothArc {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    ∃ f : smoothedSurgeryArcSource → B,
      range f = smoothedSurgeryArc R ∧ IsSmoothEmbedding 𝓘(ℝ) IAnn ∞ f ∧ IsProperMap f :=
  ⟨smoothedSurgeryArcParametrization hR hsmall, range_smoothedSurgeryArcParametrization hR hsmall,
    smoothedSurgeryArcParametrization_isSmoothEmbedding hR hsmall,
    smoothedSurgeryArcParametrization_isProperMap hR hsmall⟩

end JainFirst.Pairwise.GraphTrace
