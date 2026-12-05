module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeResidual
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Smoothness of the residual readout and of the fibre derivative along a section (package X5)

* `contDiffAt_tubeResidual`: the residual readout of a `C²` tube is `C¹` in the jet at a point with an
  injective fibre derivative;
* `vertical_eq_fderivWithin_comp_inr`, `contDiffOn_vertical_along`: on a product `s ×ˢ ball` the fibre
  derivative along a smooth section is smooth up to the boundary of `s`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Pairwise

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem vertical_eq_comp_inr {τ : Point × E → W} {w : Point} {y : E}
    (hτ : DifferentiableAt ℝ τ (w, y)) :
    vertical τ w y = (fderiv ℝ τ (w, y)).comp (ContinuousLinearMap.inr ℝ Point E) :=
  (hτ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right w y)).fderiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem horizontal_eq_comp_inl {τ : Point × E → W} {w : Point} {y : E}
    (hτ : DifferentiableAt ℝ τ (w, y)) :
    horizontal τ w y = (fderiv ℝ τ (w, y)).comp (ContinuousLinearMap.inl ℝ Point E) :=
  (hτ.hasFDerivAt.comp w (hasFDerivAt_prodMk_left w y)).fderiv

/-- **The residual readout is `C¹` in the jet.** -/
theorem contDiffAt_tubeResidual {Jt : ℝ × W → W →L[ℝ] W} {τ : Point × E → W} {w : Point} {x : E}
    (hτ : ContDiffAt ℝ 2 τ (w, x)) (hJ : ContDiffAt ℝ 1 Jt (w.2, τ (w, x)))
    (hinj : Injective (vertical τ w x)) (p : E × E) :
    ContDiffAt ℝ 1 (tubeResidual Jt τ w) (x, p) := by
  let g : E → (Point × E) →L[ℝ] W := fun y ↦ fderiv ℝ τ (w, y)
  have hsl : ContDiffAt ℝ 2 (fun y : E ↦ ((w, y) : Point × E)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hg : ContDiffAt ℝ 1 g x :=
    (hτ.fderiv_right (m := 1) (by norm_num)).comp x (hsl.of_le (by norm_num))
  have hτw : ContDiffAt ℝ 1 (fun y : E ↦ τ (w, y)) x := (hτ.comp x hsl).of_le (by norm_num)
  have hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ τ (w, y) := by
    have hc : Tendsto (fun y : E ↦ ((w, y) : Point × E)) (𝓝 x) (𝓝 (w, x)) :=
      (continuous_const.prodMk continuous_id).tendsto x
    exact hc.eventually ((hτ.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by norm_num))
  let F : E × E × E → E := fun q ↦
    cobordismFixedBoundary_smoothLeftInverse ((g q.1).comp (ContinuousLinearMap.inr ℝ Point E))
      ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (1, 0) +
        (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.1 +
        Jt (w.2, τ (w, q.1)) ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (0, 1) +
          (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.2))
  have hev : tubeResidual Jt τ w =ᶠ[𝓝 (x, p)] F := by
    have hc : Tendsto (fun q : E × E × E ↦ q.1) (𝓝 (x, p)) (𝓝 x) := continuous_fst.tendsto _
    filter_upwards [hc.eventually hdiff] with q hq
    simp only [tubeResidual, tubeAmbientResidual, F, g, vertical_eq_comp_inr hq,
      horizontal_eq_comp_inl hq]
  have hfst : ContDiffAt ℝ 1 (fun q : E × E × E ↦ g q.1) (x, p) := hg.comp (f := fun q : E × E × E ↦ q.1) (x, p) contDiffAt_fst
  have hV : ContDiffAt ℝ 1 (fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inr ℝ Point E))
      (x, p) := hfst.clm_comp contDiffAt_const
  have hH : ContDiffAt ℝ 1 (fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inl ℝ Point E))
      (x, p) := hfst.clm_comp contDiffAt_const
  have hJq : ContDiffAt ℝ 1 (fun q : E × E × E ↦ Jt (w.2, τ (w, q.1))) (x, p) :=
    hJ.comp (x, p) (contDiffAt_const.prodMk
      ((hτ.of_le (by norm_num)).comp (x, p) (contDiffAt_const.prodMk contDiffAt_fst)))
  have hinj' : Injective ((g x).comp (ContinuousLinearMap.inr ℝ Point E)) := by
    rwa [← vertical_eq_comp_inr hdiff.self_of_nhds]
  have hL : ContDiffAt ℝ 1 (cobordismFixedBoundary_smoothLeftInverse (E := E) (W := W))
      ((g x).comp (ContinuousLinearMap.inr ℝ Point E)) :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.contDiffAt
      (isOpen_injective_frames.mem_nhds hinj')).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun q : E × E × E ↦
      (g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (1, 0) +
        (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.1 +
        Jt (w.2, τ (w, q.1)) ((g q.1).comp (ContinuousLinearMap.inl ℝ Point E) (0, 1) +
          (g q.1).comp (ContinuousLinearMap.inr ℝ Point E) q.2.2)) (x, p) :=
    ((hH.clm_apply contDiffAt_const).add (hV.clm_apply contDiffAt_snd.fst)).add
      (hJq.clm_apply ((hH.clm_apply contDiffAt_const).add (hV.clm_apply contDiffAt_snd.snd)))
  have hF : ContDiffAt ℝ 1 F (x, p) :=
    (ContDiffAt.comp (g := cobordismFixedBoundary_smoothLeftInverse)
      (f := fun q : E × E × E ↦ (g q.1).comp (ContinuousLinearMap.inr ℝ Point E)) (x, p) hL hV).clm_apply hR
  exact hF.congr_of_eventuallyEq hev

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- On a product with an open fibre ball, the fibre derivative is the restriction of the derivative
within the product. -/
theorem vertical_eq_fderivWithin_comp_inr {τ : Point × E → W} {s : Set Point} {r : ℝ}
    (hτ : ContDiffOn ℝ ∞ τ (s ×ˢ ball 0 r)) (hs : UniqueDiffOn ℝ s) {z : Point} (hz : z ∈ s)
    {y : E} (hy : y ∈ ball (0 : E) r) :
    vertical τ z y = (fderivWithin ℝ τ (s ×ˢ ball 0 r) (z, y)).comp
      (ContinuousLinearMap.inr ℝ Point E) := by
  have hU : UniqueDiffOn ℝ (s ×ˢ ball (0 : E) r) := UniqueDiffOn.prod hs isOpen_ball.uniqueDiffOn
  have hd : HasFDerivWithinAt τ (fderivWithin ℝ τ (s ×ˢ ball 0 r) (z, y)) (s ×ˢ ball 0 r) (z, y) :=
    ((hτ (z, y) ⟨hz, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hev : ∀ᶠ y' in 𝓝 y, ((z, y') : Point × E) ∈ s ×ˢ ball 0 r :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun y' hy' ↦ ⟨hz, hy'⟩
  exact (hd.comp_hasFDerivAt y (hasFDerivAt_prodMk_right z y) hev).fderiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- **The fibre derivative along a smooth section is smooth up to the boundary.** -/
theorem contDiffOn_vertical_along {τ : Point × E → W} {s : Set Point} {r : ℝ} {x : Point → E}
    (hτ : ContDiffOn ℝ ∞ τ (s ×ˢ ball 0 r)) (hs : UniqueDiffOn ℝ s) (hx : ContDiffOn ℝ ∞ x s)
    (hxr : ∀ z ∈ s, x z ∈ ball (0 : E) r) :
    ContDiffOn ℝ ∞ (fun z ↦ vertical τ z (x z)) s := by
  have hU : UniqueDiffOn ℝ (s ×ˢ ball (0 : E) r) := UniqueDiffOn.prod hs isOpen_ball.uniqueDiffOn
  have hD := hτ.fderivWithin (m := ∞) hU (by simp)
  have hm : MapsTo (fun z : Point ↦ ((z, x z) : Point × E)) s (s ×ˢ ball 0 r) :=
    fun z hz ↦ ⟨hz, hxr z hz⟩
  have hc := (hD.comp (contDiffOn_id.prodMk hx) hm).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Point E))
  refine hc.congr fun z hz ↦ ?_
  exact vertical_eq_fderivWithin_comp_inr hτ hs hz (hxr z hz)

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy
