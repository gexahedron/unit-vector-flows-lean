module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Area and equation under holomorphic changes of source

Holomorphic injections preserve the integral of the pullback two-form on their image.
The pointwise Jacobian identity supplies the change-of-variables input needed by the
sphere rescaling interfaces in Pablo Suárez-Serrato's `gromov-genus0-compactness`,
`Analysis/HoferRescaling.lean`. Here it is proved against the pinned Tau Ceti conformal
area formula and the project's manifold-valued density. It applies to both interior
and boundary rescalings.

In particular, a disc automorphism preserves the holomorphic equation and the exact
disc area. `Disc.precompose` includes an exposed formula for the resulting map, so it
can be used by later rescaling proofs across module boundaries.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The within derivative of precomposition by a holomorphic map is given by complex
multiplication in the source tangent space. This also applies at a straight boundary. -/
theorem mfderivWithin_comp_complex {u : ℂ → M} {f : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hmap : MapsTo f S T)
    (hf : DifferentiableAt ℂ f z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u T (f z))
    (q : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ f) S z q =
      mfderivWithin 𝓘(ℝ, ℂ) I u T (f z) (deriv f z * q) := by
  have hd := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hm : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f S z q = deriv f z * q := by
    rw [mfderivWithin_eq_fderivWithin, hd.hasFDerivWithinAt.fderivWithin hS]
    change q * deriv f z = deriv f z * q
    exact mul_comm _ _
  have hf' : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f S z :=
    (hf.restrictScalars ℝ).mdifferentiableAt.mdifferentiableWithinAt
  have hc := mfderivWithin_comp z hu hf' hmap hS.uniqueMDiffWithinAt
  exact (DFunLike.congr_fun hc (show TangentSpace 𝓘(ℝ, ℂ) z from q)).trans (by
    rw [ContinuousLinearMap.comp_apply, hm])

variable [IsManifold I ∞ M]

/-- Complex multiplication changes the pullback two-form by the squared norm of the
complex derivative. No holomorphic equation for the target-valued map is required. -/
theorem boundaryAreaDensity_comp_complex (form : SmoothTwoForm I M)
    {u : ℂ → M} {f : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hmap : MapsTo f S T)
    (hf : DifferentiableAt ℂ f z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u T (f z)) :
    boundaryAreaDensity form (u ∘ f) S z =
      ‖deriv f z‖ ^ 2 • boundaryAreaDensity form u T (f z) := by
  let D : ℂ →L[ℝ] TangentSpace I (u (f z)) := mfderivWithin 𝓘(ℝ, ℂ) I u T (f z)
  let c := deriv f z
  simp only [boundaryAreaDensity, mfderivWithin_comp_complex hS hmap hf hu, mul_one]
  change form.eval₂ (u (f z)) (D c) (D (c * Complex.I)) =
    ‖c‖ ^ 2 • form.eval₂ (u (f z)) (D 1) (D Complex.I)
  have h₁ := D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I c
  have h₂ := D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I (c * Complex.I)
  simp only [ContinuousLinearMap.coe_coe] at h₁ h₂
  simp only [mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_sub, add_zero] at h₂
  rw [h₁, h₂]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [SmoothBundleForm.eval₂_swap form _ (D Complex.I) (D 1), Complex.sq_norm,
    Complex.normSq_apply]
  ring

/-- Holomorphic injective rescaling preserves the exact area on the rescaled source.
The domain can be an interior region or a region with boundary. -/
theorem integral_boundaryAreaDensity_comp_complex (form : SmoothTwoForm I M)
    {u : ℂ → M} {f : ℂ → ℂ} {S T : Set ℂ}
    (hS : MeasurableSet S) (huniq : UniqueDiffOn ℝ S) (hmap : MapsTo f S T)
    (hf : ∀ z ∈ S, DifferentiableAt ℂ f z) (hinj : InjOn f S)
    (hu : ∀ z ∈ S, MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u T (f z)) :
    (∫ z in S, boundaryAreaDensity form (u ∘ f) S z) =
      ∫ w in f '' S, boundaryAreaDensity form u T w := by
  rw [integral_image_eq_integral_norm_deriv_sq_smul hf hS hinj]
  exact setIntegral_congr_fun hS fun z hz ↦
    boundaryAreaDensity_comp_complex form (huniq z hz) hmap (hf z hz) (hu z hz)

private theorem integral_closedDisc_eq_openDisc (g : ℂ → ℝ) :
    (∫ z in Floer.closedDisc, g z) = ∫ z in Floer.openDisc, g z := by
  apply setIntegral_congr_set
  have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (0 : ℂ) 1 := ae_iff.2 (by
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : ℂ) 1)
  filter_upwards [hnull] with z hz
  simp only [mem_sphere] at hz
  simp only [Floer.closedDisc, Floer.openDisc, mem_closedBall, mem_ball]
  exact ⟨fun h ↦ lt_of_le_of_ne h hz, le_of_lt⟩

end JainFirst.StableExtraction

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}

/-- Precomposition as a smooth disc, with an exposed map formula for later modules. -/
@[expose]
def Disc.precompose (u : Disc I L) (f : DiscAutomorphism) : Disc I L where
  toFun := u ∘ f.toFun
  smooth := u.smooth.comp f.contDiffOn_closedDisc.contMDiffOn f.mapsTo_closed
  boundary := u.boundary.comp f.boundary

/-- A disc automorphism preserves the holomorphic equation. -/
theorem Disc.IsHolomorphic.precompose {u : Disc I L} (hu : u.IsHolomorphic J)
    (f : DiscAutomorphism) : (u.precompose f).IsHolomorphic J := by
  intro z hz
  have hf : DifferentiableAt ℂ f.toFun z :=
    f.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I u (f.toFun z) :=
    (u.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds (f.interior hz))
      ball_subset_closedBall)).mdifferentiableAt (by simp)
  have hc (q : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ f.toFun) z q =
      mfderiv 𝓘(ℝ, ℂ) I u (f.toFun z) (deriv f.toFun z * q) := by
    simpa only [mfderivWithin_univ] using StableExtraction.mfderivWithin_comp_complex
      (uniqueDiffWithinAt_univ : UniqueDiffWithinAt ℝ (univ : Set ℂ) z)
      (mapsTo_univ f.toFun univ) hf hd.mdifferentiableWithinAt q
  change mfderiv 𝓘(ℝ, ℂ) I (u ∘ f.toFun) z Complex.I =
    J (u (f.toFun z)) (mfderiv 𝓘(ℝ, ℂ) I (u ∘ f.toFun) z (1 : ℂ))
  rw [hc, hc, mul_one]
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u (f.toFun z)
  let A : E →L[ℝ] E := J.toEndomorphism (u (f.toFun z))
  exact D.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap)
    (hu _ (f.interior hz)) (J.apply_apply _) _

/-- A holomorphic disc reparametrized by a disc automorphism. -/
@[expose]
def HolomorphicDisc.reparametrize (u : HolomorphicDisc I L J) (f : DiscAutomorphism) :
    HolomorphicDisc I L J := ⟨u.val.precompose f, u.property.precompose f⟩

/-- A disc automorphism preserves the exact area, without requiring a closed or tame
two-form. The change of variables is performed on the open disc; the boundary is null. -/
theorem Disc.area_precompose (form : SmoothTwoForm I M) (u : Disc I L)
    (f : DiscAutomorphism) : (u.precompose f).area form = u.area form := by
  have huniq : UniqueDiffOn ℝ closedDisc := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  have himage : f.toFun '' openDisc = openDisc := by
    refine f.interior.image_subset.antisymm fun z hz ↦ ?_
    exact ⟨f.invFun z, f.interior_inv hz, f.inverse.2 (ball_subset_closedBall hz)⟩
  have hf (z : ℂ) (hz : z ∈ openDisc) : DifferentiableAt ℂ f.toFun z :=
    f.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)
  calc
    (u.precompose f).area form =
        ∫ z in openDisc, boundaryAreaDensity form (u ∘ f.toFun) closedDisc z := by
      simpa only [Disc.area, Disc.precompose] using
        StableExtraction.integral_closedDisc_eq_openDisc
          (boundaryAreaDensity form (u ∘ f.toFun) closedDisc)
    _ = ∫ z in openDisc,
        ‖deriv f.toFun z‖ ^ 2 • boundaryAreaDensity form u closedDisc (f.toFun z) := by
      refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
      exact StableExtraction.boundaryAreaDensity_comp_complex form
        (huniq z (ball_subset_closedBall hz)) f.mapsTo_closed (hf z hz)
        ((u.smooth.mdifferentiableOn (by simp)) _ (f.mapsTo_closed (ball_subset_closedBall hz)))
    _ = ∫ z in f.toFun '' openDisc, boundaryAreaDensity form u closedDisc z :=
      (integral_image_eq_integral_norm_deriv_sq_smul hf measurableSet_ball
        (f.inverse.1.injOn.mono ball_subset_closedBall) _).symm
    _ = u.area form := by
      rw [himage]
      simpa only [Disc.area] using
        (StableExtraction.integral_closedDisc_eq_openDisc
          (boundaryAreaDensity form u closedDisc)).symm

end JainFirst.Floer
