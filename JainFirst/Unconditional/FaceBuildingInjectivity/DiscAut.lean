module

public import JainFirst.Unconditional.Extraction.LevelChartConvergence

/-!
# Sphere automorphisms preserving the closed disc are disc automorphisms

Blueprint action `face-list--face-building-injectivity`.

The generated reparametrizations of full buildings (`NativeInterface.V2.BuildingReparametrizes`) act on
every component by a holomorphic automorphism `σ` of the Riemann sphere (`Floer.SphereAutomorphism`),
whereas the native moduli of polygons and of marked discs are quotients by disc automorphisms
(`Floer.DiscAutomorphism`). This file restricts:

* `closedDiscImage`: the closed unit disc in the Riemann sphere; `interior_closedDiscImage`: its interior
  is the open unit disc;
* `sphereDiscAut σ hσ`: for a sphere automorphism with `σ '' closedDiscImage = closedDiscImage`, the disc
  automorphism given by the affine reading `Extraction.affineRead σ` (inverse `affineRead σ.symm`);
* `coe_sphereDiscAut`: on the closed disc, `σ z = sphereDiscAut σ hσ z`.
-/

@[expose] public noncomputable section

open Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FaceBuildingInjectivity

open JainFirst.Floer JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The closed unit disc in the Riemann sphere. -/
def closedDiscImage : Set (OnePoint ℂ) := (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc

/-- The interior of the closed unit disc in the Riemann sphere is the open unit disc. -/
theorem interior_closedDiscImage :
    interior closedDiscImage = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' openDisc := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨z, -, rfl⟩ := interior_subset hp
    have hpre : (fun w : ℂ ↦ (w : OnePoint ℂ)) ⁻¹' interior closedDiscImage ⊆ interior closedDisc := by
      refine (preimage_interior_subset_interior_preimage OnePoint.continuous_coe).trans ?_
      apply interior_mono
      intro w hw
      obtain ⟨w', hw', he⟩ := hw
      rw [← OnePoint.coe_injective he]
      exact hw'
    have hz := hpre hp
    rw [interior_closedBall' (0 : ℂ) 1] at hz
    exact ⟨z, hz, rfl⟩
  · apply interior_maximal
    · exact image_mono ball_subset_closedBall
    · exact OnePoint.isOpenMap_coe _ isOpen_ball

/-- A point of the closed disc is sent into the closed disc, at the value of the affine reading. -/
theorem sphere_coe_closedDisc {σ : SphereAutomorphism} (hσ : σ '' closedDiscImage = closedDiscImage)
    {z : ℂ} (hz : z ∈ closedDisc) :
    σ (z : OnePoint ℂ) = ((affineRead σ z : ℂ) : OnePoint ℂ) ∧ affineRead σ z ∈ closedDisc := by
  have hmem : σ (z : OnePoint ℂ) ∈ closedDiscImage := by
    rw [← hσ]
    exact mem_image_of_mem _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, he⟩ := hmem
  have hr : affineRead σ z = w := by
    unfold affineRead
    rw [← he]
    rfl
  rw [hr]
  exact ⟨he.symm, hw⟩

/-- The inverse of a sphere automorphism preserving the closed disc preserves it. -/
theorem symm_image_closedDiscImage {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) : σ.symm '' closedDiscImage = closedDiscImage := by
  conv_lhs => rw [← hσ]
  rw [image_image]
  simp

/-- A sphere automorphism preserving the closed disc preserves its interior. -/
theorem image_interior_closedDiscImage {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) :
    σ '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' openDisc) = (fun z : ℂ ↦ (z : OnePoint ℂ)) '' openDisc := by
  rw [← interior_closedDiscImage]
  have h := σ.toHomeomorph.image_interior closedDiscImage
  rw [Diffeomorph.coe_toHomeomorph] at h
  rw [h, hσ]

/-- The affine reading of a sphere automorphism preserving the closed disc maps the open disc into the
open disc. -/
theorem affineRead_mem_openDisc {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) {z : ℂ} (hz : z ∈ openDisc) :
    affineRead σ z ∈ openDisc := by
  have hzc : z ∈ closedDisc := ball_subset_closedBall hz
  have hmem : σ (z : OnePoint ℂ) ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' openDisc := by
    rw [← image_interior_closedDiscImage hσ]
    exact mem_image_of_mem _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, he⟩ := hmem
  rw [(sphere_coe_closedDisc hσ hzc).1] at he
  rw [← OnePoint.coe_injective he]
  exact hw

/-- The affine reading of a sphere automorphism preserving the closed disc maps the boundary circle into
the boundary circle. -/
theorem affineRead_mem_discBoundary {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) {z : ℂ} (hz : z ∈ discBoundary) :
    affineRead σ z ∈ discBoundary := by
  have hzc : z ∈ closedDisc := sphere_subset_closedBall hz
  obtain ⟨he, hwc⟩ := sphere_coe_closedDisc hσ hzc
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hwc) with hlt | heq
  · exfalso
    have hint := affineRead_mem_openDisc (symm_image_closedDiscImage hσ)
      (show affineRead σ z ∈ openDisc from mem_ball_zero_iff.2 hlt)
    have hback := (sphere_coe_closedDisc (symm_image_closedDiscImage hσ) hwc).1
    rw [← he, Diffeomorph.symm_apply_apply] at hback
    rw [← OnePoint.coe_injective hback] at hint
    exact (lt_irrefl (1 : ℝ)) (by
      have h1 := mem_ball_zero_iff.1 hint
      rwa [mem_sphere_zero_iff_norm.1 hz] at h1)
  · exact mem_sphere_zero_iff_norm.2 heq

/-- The two affine readings are inverse on the closed disc. -/
theorem affineRead_symm_affineRead {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) {z : ℂ} (hz : z ∈ closedDisc) :
    affineRead σ.symm (affineRead σ z) = z := by
  obtain ⟨he, hwc⟩ := sphere_coe_closedDisc hσ hz
  have hback := (sphere_coe_closedDisc (symm_image_closedDiscImage hσ) hwc).1
  rw [← he, Diffeomorph.symm_apply_apply] at hback
  exact (OnePoint.coe_injective hback).symm

/-- The two affine readings are inverse on the closed disc, in the other order. -/
theorem affineRead_affineRead_symm {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) {z : ℂ} (hz : z ∈ closedDisc) :
    affineRead σ (affineRead σ.symm z) = z := by
  obtain ⟨he, hwc⟩ := sphere_coe_closedDisc (symm_image_closedDiscImage hσ) hz
  have hback := (sphere_coe_closedDisc hσ hwc).1
  rw [← he, Diffeomorph.apply_symm_apply] at hback
  exact (OnePoint.coe_injective hback).symm

/-- The affine reading is holomorphic where the sphere automorphism is finite. -/
theorem differentiableAt_affineRead (σ : SphereAutomorphism) {z : ℂ}
    (hz : σ (z : OnePoint ℂ) ≠ OnePoint.infty) : DifferentiableAt ℂ (affineRead σ) z := by
  obtain ⟨g, hden, -, he⟩ := affineRead_sphere_local σ hz
  refine DifferentiableAt.congr_of_eventuallyEq ?_ he
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ g 0 0 * w + g 0 1) z := by fun_prop
  have hdenf : DifferentiableAt ℂ (fun w : ℂ ↦ g 1 0 * w + g 1 1) z := by fun_prop
  exact hnum.div hdenf hden

/-- A sphere automorphism preserving the closed disc is finite on it. -/
theorem sphere_ne_infty_of_closedDisc {σ : SphereAutomorphism}
    (hσ : σ '' closedDiscImage = closedDiscImage) {z : ℂ} (hz : z ∈ closedDisc) :
    σ (z : OnePoint ℂ) ≠ OnePoint.infty := by
  rw [(sphere_coe_closedDisc hσ hz).1]
  exact OnePoint.coe_ne_infty _

/-- **The restriction of a sphere automorphism preserving the closed disc**, as a disc automorphism:
the affine reading of `σ`, with inverse the affine reading of `σ.symm`. -/
def sphereDiscAut (σ : SphereAutomorphism) (hσ : σ '' closedDiscImage = closedDiscImage) :
    DiscAutomorphism where
  toFun := affineRead σ
  invFun := affineRead σ.symm
  inverse := by
    exact ⟨fun z hz ↦ affineRead_symm_affineRead hσ hz,
      fun z hz ↦ affineRead_affineRead_symm hσ hz⟩
  interior := fun _ hz ↦ affineRead_mem_openDisc hσ hz
  interior_inv := fun _ hz ↦ affineRead_mem_openDisc (symm_image_closedDiscImage hσ) hz
  boundary := fun _ hz ↦ affineRead_mem_discBoundary hσ hz
  boundary_inv := fun _ hz ↦ affineRead_mem_discBoundary (symm_image_closedDiscImage hσ) hz
  continuous := fun _ hz ↦
    (contDiffAt_affineRead σ (sphere_ne_infty_of_closedDisc hσ hz)).continuousAt.continuousWithinAt
  continuous_inv := fun _ hz ↦
    (contDiffAt_affineRead σ.symm (sphere_ne_infty_of_closedDisc (symm_image_closedDiscImage hσ)
      hz)).continuousAt.continuousWithinAt
  holomorphic := fun _ hz ↦ (differentiableAt_affineRead σ
    (sphere_ne_infty_of_closedDisc hσ (ball_subset_closedBall hz))).differentiableWithinAt
  holomorphic_inv := fun _ hz ↦ (differentiableAt_affineRead σ.symm
    (sphere_ne_infty_of_closedDisc (symm_image_closedDiscImage hσ)
      (ball_subset_closedBall hz))).differentiableWithinAt

/-- The restriction is the affine reading of the sphere automorphism. -/
theorem sphereDiscAut_toFun (σ : SphereAutomorphism) (hσ : σ '' closedDiscImage = closedDiscImage) :
    (sphereDiscAut σ hσ).toFun = affineRead σ := rfl

/-- **On the closed disc the sphere automorphism is its restriction.** -/
theorem coe_sphereDiscAut {σ : SphereAutomorphism} (hσ : σ '' closedDiscImage = closedDiscImage)
    {z : ℂ} (hz : z ∈ closedDisc) :
    σ (z : OnePoint ℂ) = (((sphereDiscAut σ hσ).toFun z : ℂ) : OnePoint ℂ) :=
  (sphere_coe_closedDisc hσ hz).1

end JainFirst.Unconditional.FaceBuildingInjectivity
