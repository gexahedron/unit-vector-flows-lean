module

public import JainFirst.StableExtractionReparametrize
public import JainFirst.BoundaryBootstrapRemoval
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Compactifying finite-area half-planes

The holomorphic involution `z ↦ -1 / z` preserves the closed upper half-plane.
Finite area is preserved under this change of variables. The unconditional boundary
removal theorem then fills the inverted map smoothly at zero. A Cayley change of source
gives a smooth holomorphic disc, including its omitted boundary point, with exactly
the half-plane area.

Closedness of the two-form is an explicit assumption. It supplies the relative primitive
used to prove the puncture limit; no puncture limit or Sobolev bootstrap is assumed here.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A holomorphic change of the source preserves the within Cauchy–Riemann equation.
The source and target source sets may have boundary. -/
theorem cauchyRiemann_comp_complex {u : ℂ → M} {f : ℂ → ℂ}
    {S T : Set ℂ} {z : ℂ} {J : SmoothAlmostComplexStructure I M}
    (hS : UniqueDiffWithinAt ℝ S z) (hmap : MapsTo f S T)
    (hf : DifferentiableAt ℂ f z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u T (f z))
    (hcr : mfderivWithin 𝓘(ℝ, ℂ) I u T (f z) Complex.I =
      J (u (f z)) (mfderivWithin 𝓘(ℝ, ℂ) I u T (f z) (1 : ℂ))) :
    mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ f) S z Complex.I =
      J ((u ∘ f) z) (mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ f) S z (1 : ℂ)) := by
  rw [mfderivWithin_comp_complex hS hmap hf hu,
    mfderivWithin_comp_complex hS hmap hf hu, mul_one]
  let D : ℂ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℂ) I u T (f z)
  let A : E →L[ℝ] E := J.toEndomorphism (u (f z))
  exact D.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap)
    hcr (J.apply_apply _) _

/-- The holomorphic involution of the half-plane which exchanges zero and infinity. -/
@[expose]
def halfPlaneInversion (z : ℂ) : ℂ := -z⁻¹

private theorem halfPlaneInversion_mapsTo :
    MapsTo halfPlaneInversion boundaryHalfPlane boundaryHalfPlane := by
  intro z hz
  change 0 ≤ (-z⁻¹).im
  simpa only [neg_im, inv_im, neg_div, neg_neg] using
    div_nonneg hz (normSq_nonneg z)

private theorem halfPlaneInversion_involutive : Involutive halfPlaneInversion := by
  intro z
  simp [halfPlaneInversion]

private theorem halfPlaneInversion_differentiableAt {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ halfPlaneInversion z :=
  (differentiableAt_inv_iff.2 hz).neg

private theorem halfPlaneInversion_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ halfPlaneInversion z :=
    ((contDiffAt_inv ℂ hz).neg : ContDiffAt ℂ ∞ halfPlaneInversion z).restrict_scalars ℝ

/-- Inversion preserves integrability of the symplectic area density on the complete
half-plane. The map is required to be differentiable up to the real edge. -/
theorem integrableOn_halfPlaneInversion_areaDensity
    (form : SmoothTwoForm I M) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u boundaryHalfPlane)
    (harea : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane) :
    IntegrableOn (boundaryAreaDensity form (u ∘ halfPlaneInversion) boundaryHalfPlane)
      boundaryHalfPlane := by
  let S := boundaryHalfPlane \ ({0} : Set ℂ)
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const continuous_im).measurableSet.diff (measurableSet_singleton 0)
  have hi : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (halfPlaneInversion '' S) := harea.mono_set
    ((halfPlaneInversion_mapsTo.mono_left sdiff_subset).image_subset)
  rw [integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
    (fun z (hz : z ∈ S) ↦ halfPlaneInversion_differentiableAt hz.2) hS
    halfPlaneInversion_involutive.injective.injOn] at hi
  have heq (z : ℂ) (hz : z ∈ S) :
      boundaryAreaDensity form (u ∘ halfPlaneInversion) boundaryHalfPlane z =
        ‖deriv halfPlaneInversion z‖ ^ 2 •
          boundaryAreaDensity form u boundaryHalfPlane (halfPlaneInversion z) :=
    boundaryAreaDensity_comp_complex form (uniqueDiffOn_setOfPred_le_im 0 z hz.1)
      halfPlaneInversion_mapsTo (halfPlaneInversion_differentiableAt hz.2)
      (hu.mdifferentiableOn one_ne_zero _ (halfPlaneInversion_mapsTo hz.1))
  have hi' : IntegrableOn
      (boundaryAreaDensity form (u ∘ halfPlaneInversion) boundaryHalfPlane) S :=
    hi.congr_fun (fun z hz ↦ (heq z hz).symm) hS
  exact hi'.congr_set_ae (sdiff_null_ae_eq_self (measure_singleton (0 : ℂ))).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {j : N → M}

/-- A finite-area smooth holomorphic half-plane compactifies smoothly at infinity in
the boundary chart `z ↦ -1/z`. This discharges the limit and the boundary bootstrap. -/
theorem exists_smooth_halfPlane_filling_at_infinity
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' j) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u boundaryHalfPlane)
    (hcr : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (hub : ∀ z : ℂ, z.im = 0 → u z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane) :
    ∃ q ∈ range j, ∃ r > 0,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Function.update (u ∘ halfPlaneInversion) 0 q)
        (boundaryHalfPlane ∩ ball 0 r) ∧
      ∀ z ∈ boundaryHalfPlane ∩ ball 0 r,
        mfderivWithin 𝓘(ℝ, ℂ) I (Function.update (u ∘ halfPlaneInversion) 0 q)
            boundaryHalfPlane z Complex.I =
          J (Function.update (u ∘ halfPlaneInversion) 0 q z)
            (mfderivWithin 𝓘(ℝ, ℂ) I (Function.update (u ∘ halfPlaneInversion) 0 q)
              boundaryHalfPlane z (1 : ℂ)) := by
  have hreg : ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u ∘ halfPlaneInversion)
      (boundaryHalfPlane ∩ (ball 0 1 \ {0})) :=
    hu.comp (contMDiffOn_iff_contDiffOn.2 fun z hz ↦
      ((halfPlaneInversion_contDiffAt hz.2.2).of_le (by norm_num)).contDiffWithinAt)
      (halfPlaneInversion_mapsTo.mono_left inter_subset_left)
  have hcr' (z : ℂ) (hz : z ∈ boundaryHalfPlane ∩ (ball 0 1 \ {0})) :
      mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ halfPlaneInversion) boundaryHalfPlane z Complex.I =
        J ((u ∘ halfPlaneInversion) z)
          (mfderivWithin 𝓘(ℝ, ℂ) I (u ∘ halfPlaneInversion) boundaryHalfPlane z (1 : ℂ)) :=
    cauchyRiemann_comp_complex (uniqueDiffOn_setOfPred_le_im 0 z hz.1)
      halfPlaneInversion_mapsTo (halfPlaneInversion_differentiableAt hz.2.2)
      (hu.mdifferentiableOn (by norm_num) _ (halfPlaneInversion_mapsTo hz.1))
      (hcr _ (halfPlaneInversion_mapsTo hz.1))
  have htrace (z : ℂ) (_ : z ∈ ball 0 1 \ ({0} : Set ℂ)) (hz : z.im = 0) :
      (u ∘ halfPlaneInversion) z ∈ range j := by
    apply hub
    simp [halfPlaneInversion, inv_im, hz]
  obtain ⟨q, hq, -, -, r, hr, hsmooth, heq⟩ :=
    exists_smooth_lagrangian_boundary_filling_of_isClosed hω hclosed hJ hL
      (by simp : (0 : ℂ).im = 0) one_pos hreg hcr' htrace
      ((integrableOn_halfPlaneInversion_areaDensity form (hu.of_le (by norm_num)) harea).mono_set
        inter_subset_left)
  exact ⟨q, hq, r, hr.1, hsmooth, heq⟩

end JainFirst.StableExtraction
