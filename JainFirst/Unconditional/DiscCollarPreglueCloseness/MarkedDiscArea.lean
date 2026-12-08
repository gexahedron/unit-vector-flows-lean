module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PreglueCore
public import JainFirst.StableExtractionReparametrize
public import JainFirst.StableExtraction2Area
public import JainFirst.Floer.MinimalDiscAutomorphismRealization
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-! The area in the precise marked half-plane chart used for the native
disc preglue is the area of that same attached disc. The cutoff is not
inserted in this area comparison; the only source changes are the actual
unit rotation at the mark and the original standard Cayley coordinate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁} {upper : Bool}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
theorem actualMarkedDisc_halfPlane_smooth_area (d : AttachedDisc x upper) :
    let v := fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v upperHalfPlane ∧
    IntegrableOn (boundaryAreaDensity form v upperHalfPlane) upperHalfPlane ∧
    (∫ z in upperHalfPlane, boundaryAreaDensity form v upperHalfPlane z) = d.disc.area form := by
  let f := DiscAutomorphism.rotation (Complex.arg (d.mark : ℂ))
  let u := d.disc.precompose f
  let S := closedDisc
  let T := upperHalfPlane
  have hm : ‖(d.mark : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 d.mark.property
  have hrot : Complex.exp (((Complex.arg (d.mark : ℂ) : ℝ) : ℂ) * Complex.I)
      = (d.mark : ℂ) := by
    simpa only [hm,Complex.ofReal_one,one_mul] using
      Complex.norm_mul_exp_arg_mul_I (d.mark : ℂ)
  have heq : u ∘ standardCayley = (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) := by
    funext z
    change d.disc (Complex.exp (((Complex.arg (d.mark : ℂ) : ℝ) : ℂ) * Complex.I) *
      standardCayley z) = _
    rw [hrot]
  have hT : MeasurableSet T :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hbij : BijOn standardCayley T (S \ {1}) := by
    exact bijOn_sub_I_div_add_I_im_nonneg
  have hmaps : MapsTo standardCayley T S := hbij.mapsTo.mono_right sdiff_subset
  have hU : UniqueDiffOn ℝ T := uniqueDiffOn_setOfPred_le_im 0
  have hV : UniqueDiffOn ℝ S := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0,mem_ball_self one_pos⟩)
  have hfn (z : ℂ) (hz : z ∈ T) : DifferentiableAt ℂ standardCayley z :=
    (differentiableAt_id.sub (differentiableAt_const _)).div
      (differentiableAt_id.add (differentiableAt_const _))
      (add_I_ne_zero_of_im_nonneg hz)
  have hc : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ standardCayley T :=
    contMDiffOn_iff_contDiffOn.2 fun z hz ↦ by
      have ha : AnalyticAt ℂ standardCayley z := (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (add_I_ne_zero_of_im_nonneg hz)
      exact ((ha.restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
  have hd (z : ℂ) (hz : z ∈ T) :
      MDifferentiableWithinAt 𝓘(ℝ,ℂ) I u S (standardCayley z) :=
    u.smooth.mdifferentiableOn (by simp) _ (hmaps hz)
  have hcArea : ContinuousOn (boundaryAreaDensity form u S) S :=
    continuousOn_boundaryAreaDensity form hV (u.smooth.of_le (by simp))
  have hiArea : IntegrableOn (boundaryAreaDensity form u S) S :=
    hcArea.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)
  have hDensity (z : ℂ) (hz : z ∈ T) :
      boundaryAreaDensity form (u ∘ standardCayley) T z =
        ‖deriv standardCayley z‖ ^ 2 • boundaryAreaDensity form u S (standardCayley z) :=
    boundaryAreaDensity_comp_complex form (hU z hz) hmaps (hfn z hz) (hd z hz)
  have hInt : IntegrableOn (boundaryAreaDensity form (u ∘ standardCayley) T) T := by
    apply (integrableOn_congr_fun hDensity hT).2
    apply (integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hfn hT hbij.injOn _).1
    rw [hbij.image_eq]
    exact hiArea.mono_set sdiff_subset
  have hArea := integral_boundaryAreaDensity_comp_complex form hT hU hmaps hfn hbij.injOn hd
  have hrestrict : (volume : Measure ℂ).restrict (S \ {1}) = volume.restrict S := by
    apply Measure.restrict_congr_set
    have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ ({1} : Set ℂ) := ae_iff.2 (by
      simp only [not_not]
      change (volume : Measure ℂ) ({1} : Set ℂ) = 0
      exact measure_singleton _)
    filter_upwards [hnull] with z hz
    simp [hz]
  rw [hbij.image_eq, hrestrict] at hArea
  refine ⟨heq ▸ u.smooth.comp hc hmaps, heq ▸ hInt,?_⟩
  rw [← heq]
  exact hArea.trans (Disc.area_precompose form d.disc f)

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.actualMarkedDisc_halfPlane_smooth_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.actualMarkedDisc_halfPlane_smooth_area
