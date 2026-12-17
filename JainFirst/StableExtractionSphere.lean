module

public import JainFirst.Floer.DiscAnalysis
public import JainFirst.CompactnessPunctureLimitSphere

/-!
# Sphere components from finite-area planes

The integrated manifold puncture-removal theorem compactifies a finite-area plane.
This file packages that extension in the frozen Floer `HolomorphicSphere` interface,
with exact equality of its affine area and the plane area. Consequently the strict
sphere bound excludes any nonconstant plane whose area is at most the disc threshold.

This is the compactification step of interior rescaling in the sphere bubble-tree
argument, also used in Pablo Suárez-Serrato's `gromov-genus0-compactness`.
The existence of a rescaled plane is not assumed through a certificate or asserted here.
The two-form is explicitly required to be symplectic, as in the integrated removal theorem.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- A finite-area holomorphic plane extends to a smooth holomorphic sphere in the Floer
interface, with the same affine map and exactly the same area. -/
theorem exists_holomorphicSphere_of_finite_area_plane
    (hω : form.IsSymplectic) (hJ : form.Tames J) {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 3 u)
    (hcr : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : Integrable (boundaryAreaDensity form u univ)) :
    ∃ s : Floer.HolomorphicSphere J,
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = u z) ∧
      s.area form = ∫ z : ℂ, boundaryAreaDensity form u univ z ∧
      Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) := by
  obtain ⟨q, hq, hsmooth, -⟩ :=
    exists_contMDiff_onePoint_elim_of_finite_area hω hJ hu hcr harea
  let v : OnePoint ℂ → M := fun x ↦ x.elim q u
  have hveq : (fun z : ℂ ↦ v (z : OnePoint ℂ)) = u := rfl
  let s : Floer.HolomorphicSphere J := ⟨v, hsmooth, by
    change ∀ z : ℂ, mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ v (w : OnePoint ℂ)) z Complex.I =
      J (v (z : OnePoint ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ ↦ v (w : OnePoint ℂ)) z (1 : ℂ))
    rw [hveq]
    exact hcr⟩
  refine ⟨s, fun _ ↦ rfl, ?_, hq⟩
  change (∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ v (w : OnePoint ℂ)) univ z) = _
  rw [hveq]

/-- A strict sphere-area bound excludes a nonconstant finite-area plane with area at most
the threshold. This is the contradiction used after extracting an interior bubble. -/
theorem plane_constant_of_area_le_of_sphere_gap
    (hω : form.IsSymplectic) (hJ : form.Tames J) {u : ℂ → M} {A : ℝ}
    (hsphere : ∀ s : Floer.HolomorphicSphere J,
      (∃ x y, s.val x ≠ s.val y) → A < s.area form)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 3 u)
    (hcr : ∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : Integrable (boundaryAreaDensity form u univ))
    (hbound : (∫ z : ℂ, boundaryAreaDensity form u univ z) ≤ A) :
    ∀ x y, u x = u y := by
  obtain ⟨s, hs, henergy, -⟩ :=
    exists_holomorphicSphere_of_finite_area_plane hω hJ hu hcr harea
  intro x y
  by_contra hxy
  have hnonconst : ∃ a b, s.val a ≠ s.val b := by
    refine ⟨(x : OnePoint ℂ), (y : OnePoint ℂ), ?_⟩
    simpa only [hs] using hxy
  have h := hsphere s hnonconst
  rw [henergy] at h
  exact h.not_ge hbound

end JainFirst.StableExtraction
