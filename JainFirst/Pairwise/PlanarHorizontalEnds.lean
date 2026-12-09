module

public import JainFirst.Pairwise.IncomingPlanarArcs

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- A smooth positive part with exact zero and linear tails. -/
def roundedPositivePart (R t : ℝ) : ℝ :=
  (RoundedAbsoluteValue.scaled R t + t) / 2

theorem contDiff_roundedPositivePart (R : ℝ) :
    ContDiff ℝ ∞ (roundedPositivePart R) :=
  ((RoundedAbsoluteValue.contDiff_scaled R).add contDiff_id).div_const 2

theorem roundedPositivePart_zero {R t : ℝ} (hR : 0 < R) (ht : t ≤ -R) :
    roundedPositivePart R t = 0 := by
  have hn : t < 0 := by linarith
  have ha : R ≤ |t| := by rw [abs_of_neg hn]; linarith
  rw [roundedPositivePart, RoundedAbsoluteValue.scaled_eq_abs_of_radius_le hR ha,
    abs_of_neg hn]
  ring

theorem roundedPositivePart_eq_self {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    roundedPositivePart R t = t := by
  have hp : 0 < t := hR.trans_le ht
  rw [roundedPositivePart, RoundedAbsoluteValue.scaled_eq_abs_of_radius_le hR
    (by simpa only [abs_of_pos hp] using ht), abs_of_pos hp]
  ring

theorem roundedPositivePart_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) :
    0 ≤ roundedPositivePart R t := by
  have h := RoundedAbsoluteValue.abs_le_scaled hR t
  have ht := neg_abs_le t
  unfold roundedPositivePart
  linarith

theorem roundedRadius_upper_bound {R : ℝ} (hR : 0 < R) (t : ℝ) :
    RoundedAbsoluteValue.scaled R t ≤ |t| + R / 2 := by
  have hd : ∀ s ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (RoundedAbsoluteValue.scaled R) s :=
    fun s _ => (RoundedAbsoluteValue.contDiff_scaled R).differentiable (by simp) s
  have hb : ∀ s ∈ (univ : Set ℝ),
      ‖deriv (RoundedAbsoluteValue.scaled R) s‖ ≤ (1 : ℝ) := by
    intro s _
    simpa only [Real.norm_eq_abs] using RoundedAbsoluteValue.deriv_scaled_abs_le_one hR s
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le hd hb
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ (0 : ℝ)) (mem_univ t)
  have hzero : RoundedAbsoluteValue.scaled R 0 = R / 2 := by
    simp [RoundedAbsoluteValue.scaled, RoundedAbsoluteValue.rounded_zero, div_eq_mul_inv]
  rw [hzero] at hl
  simp only [Real.norm_eq_abs, sub_zero, one_mul] at hl
  linarith [(abs_le.mp hl).2]

theorem roundedPositivePart_lt_shift {R q : ℝ} (hR : 0 < R) (hq : 3 * R < q) :
    roundedPositivePart R (q - 4 * R) < q := by
  have hf := roundedRadius_upper_bound hR (q - 4 * R)
  unfold roundedPositivePart
  rcases le_or_gt 0 (q - 4 * R) with h | h
  · rw [abs_of_nonneg h] at hf
    linarith
  · rw [abs_of_neg h] at hf
    linarith

/-- The exterior graph height after explicit horizontal end completion. -/
def horizontalPlanarHeight (R κ q : ℝ) : ℝ :=
  -κ * deriv (incomingPlanarPrimitive R) q - roundedPositivePart R (-q - 4 * R) +
    (κ + 1) * roundedPositivePart R (q - 4 * R)

theorem contDiff_horizontalPlanarHeight {R : ℝ} (hR : 0 < R) (κ : ℝ) :
    ContDiff ℝ ∞ (horizontalPlanarHeight R κ) := by
  have hb := (contDiff_infty_iff_deriv.mp (contDiff_incomingPlanarPrimitive hR)).2
  have hm : ContDiff ℝ ∞ (fun q : ℝ => roundedPositivePart R (-q - 4 * R)) :=
    (contDiff_roundedPositivePart R).comp
    (contDiff_id.neg.sub contDiff_const)
  have hp : ContDiff ℝ ∞ (fun q : ℝ => roundedPositivePart R (q - 4 * R)) :=
    (contDiff_roundedPositivePart R).comp
    (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.mul hb).sub hm).add (contDiff_const.mul hp)

theorem horizontalPlanarHeight_unchanged {R : ℝ} (hR : 0 < R) (κ q : ℝ)
    (hq : |q| ≤ 3 * R) :
    horizontalPlanarHeight R κ q = -κ * deriv (incomingPlanarPrimitive R) q := by
  have hm : -q - 4 * R ≤ -R := by linarith [abs_le.mp hq]
  have hp : q - 4 * R ≤ -R := by linarith [abs_le.mp hq]
  simp [horizontalPlanarHeight, roundedPositivePart_zero hR hm,
    roundedPositivePart_zero hR hp]

theorem horizontalPlanarHeight_outgoing {R : ℝ} (hR : 0 < R) (κ q : ℝ)
    (hq : q < -5 * R) : horizontalPlanarHeight R κ q = q + 4 * R := by
  have hm : R ≤ -q - 4 * R := by linarith
  have hp : q - 4 * R ≤ -R := by linarith
  rw [horizontalPlanarHeight, incomingPlanarPrimitive_deriv_zero R q (by linarith),
    roundedPositivePart_eq_self hR hm, roundedPositivePart_zero hR hp]
  ring

theorem horizontalPlanarHeight_incoming {R : ℝ} (hR : 0 < R) (κ q : ℝ)
    (hq : 5 * R < q) : horizontalPlanarHeight R κ q = q - 4 * R * (κ + 1) := by
  have hm : -q - 4 * R ≤ -R := by linarith
  have hp : R ≤ q - 4 * R := by linarith
  rw [horizontalPlanarHeight, incomingPlanarPrimitive_deriv_tail hR q (by linarith),
    roundedPositivePart_zero hR hm, roundedPositivePart_eq_self hR hp]
  ring

theorem horizontalPlanarHeight_common_outgoing {R : ℝ} (hR : 0 < R)
    (κ κ' q : ℝ) (hq : q < R / 32) :
    horizontalPlanarHeight R κ q = horizontalPlanarHeight R κ' q := by
  have hp : q - 4 * R ≤ -R := by linarith
  simp [horizontalPlanarHeight, incomingPlanarPrimitive_deriv_zero R q hq,
    roundedPositivePart_zero hR hp]

theorem horizontalPlanarHeight_incoming_separated {R q : ℝ} (hR : 0 < R)
    (hq : 3 * R < q) : horizontalPlanarHeight R 1 q < horizontalPlanarHeight R (-1) q := by
  have hm : -q - 4 * R ≤ -R := by linarith
  have ht := roundedPositivePart_lt_shift hR hq
  simp only [horizontalPlanarHeight, incomingPlanarPrimitive_deriv_tail hR q (by linarith),
    roundedPositivePart_zero hR hm]
  linarith

/-- Both completed planar arcs remain graphs over the original rotated base.
They agree with the surgery arcs on the full central interval. -/
def horizontalPlanarArc (R κ : ℝ) (ν : ℂ) (q : ℝ) : ℂ :=
  ν * ((q : ℂ) + Complex.I * (horizontalPlanarHeight R κ q : ℂ))

theorem contDiff_horizontalPlanarArc {R : ℝ} (hR : 0 < R) (κ : ℝ) (ν : ℂ) :
    ContDiff ℝ ∞ (horizontalPlanarArc R κ ν) := by
  unfold horizontalPlanarArc
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_horizontalPlanarHeight hR κ))))

theorem horizontalPlanarArc_base (R κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) (q : ℝ) :
    (ν⁻¹ * horizontalPlanarArc R κ ν q).re = q := by
  simp [horizontalPlanarArc, hν]

theorem horizontalPlanarArc_injective (R κ : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Function.Injective (horizontalPlanarArc R κ ν) := by
  intro q t h
  have hh := congrArg (fun z : ℂ => (ν⁻¹ * z).re) h
  simpa only [horizontalPlanarArc_base R κ hν] using hh

theorem horizontalPlanarArc_isProperMap {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) : IsProperMap (horizontalPlanarArc R κ ν) := by
  apply isProperMap_of_comp_of_t2 (contDiff_horizontalPlanarArc hR κ ν).continuous
    (show Continuous (fun z : ℂ => (ν⁻¹ * z).re) by fun_prop)
  have he : (fun z : ℂ => (ν⁻¹ * z).re) ∘ horizontalPlanarArc R κ ν = id :=
    funext (horizontalPlanarArc_base R κ hν)
  rw [he]
  exact isProperMap_id

theorem horizontalPlanarArc_isClosedEmbedding {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) : IsClosedEmbedding (horizontalPlanarArc R κ ν) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (contDiff_horizontalPlanarArc hR κ ν).continuous
    (horizontalPlanarArc_injective R κ hν)
    (horizontalPlanarArc_isProperMap hR κ hν).isClosedMap

theorem horizontalPlanarArc_fderiv_injective {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) (q : ℝ) :
    Function.Injective (fderiv ℝ (horizontalPlanarArc R κ ν) q) := by
  let g : ℂ → ℝ := fun z => (ν⁻¹ * z).re
  have hg : Differentiable ℝ g := by unfold g; fun_prop
  have hγ := (contDiff_horizontalPlanarArc hR κ ν).differentiable (by simp) q
  have he : g ∘ horizontalPlanarArc R κ ν = id :=
    funext (horizontalPlanarArc_base R κ hν)
  have hd := fderiv_comp q (hg _) hγ
  rw [he, fderiv_id] at hd
  intro u w hw
  have hv := congrArg (fderiv ℝ g (horizontalPlanarArc R κ ν q)) hw
  have hu := congrArg (fun L : ℝ →L[ℝ] ℝ => L u) hd
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ => L w) hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    hu.trans (hv.trans hh.symm)

theorem horizontalPlanarArc_isSmoothEmbedding {R : ℝ} (hR : 0 < R) (κ : ℝ)
    {ν : ℂ} (hν : ν ≠ 0) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (horizontalPlanarArc R κ ν) := by
  refine ⟨(contDiff_horizontalPlanarArc hR κ ν).contMDiff.isImmersion_of_injective_mfderiv
    (by simp) ?_, (horizontalPlanarArc_isClosedEmbedding hR κ hν).isEmbedding⟩
  intro q
  rw [mfderiv_eq_fderiv]
  exact horizontalPlanarArc_fderiv_injective hR κ hν q

theorem horizontalPlanarArc_unchanged {R : ℝ} (hR : 0 < R) (κ : ℝ) (ν : ℂ)
    (q : ℝ) (hq : |q| ≤ 3 * R) :
    horizontalPlanarArc R κ ν q = incomingPlanarArc R κ ν q := by
  rw [horizontalPlanarArc, horizontalPlanarHeight_unchanged hR κ q hq]
  simp [incomingPlanarArc, sub_eq_add_neg]

theorem horizontalPlanarArc_common_outgoing {R : ℝ} (hR : 0 < R)
    (κ κ' : ℝ) (ν : ℂ) (q : ℝ) (hq : q < R / 32) :
    horizontalPlanarArc R κ ν q = horizontalPlanarArc R κ' ν q := by
  rw [horizontalPlanarArc, horizontalPlanarArc,
    horizontalPlanarHeight_common_outgoing hR κ κ' q hq]

end JainFirst.Pairwise.GraphTrace
