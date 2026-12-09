module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Normalization of the original full cylindrical ambient product

The complex coordinate is unchanged.  Every sphere factor is normalized in
its original position, including the two distinguished factors.  The open
domain is exactly the domain preserved by the actual moving shear.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- A total extension of radial normalization, used only away from zero. -/
def normalizeSphere (x : Vec3) : UnitSphere :=
  sphereProductNormalize Unit (fun _ ↦ x) ()

theorem contMDiffOn_normalizeSphere :
    ContMDiffOn 𝓘(ℝ, Vec3) (𝓡 2) ∞ normalizeSphere {x | x ≠ 0} := by
  have hc : ContDiff ℝ ∞ (fun x : Vec3 ↦ (fun _ : Unit ↦ x)) :=
    contDiff_pi.2 (fun _ ↦ contDiff_id)
  have hMap : MapsTo (fun x : Vec3 ↦ (fun _ : Unit ↦ x))
      {x : Vec3 | x ≠ 0} (sphereProductAmbientOpen Unit) := by
    intro x hx _
    exact hx
  have h : ContMDiffOn 𝓘(ℝ, Vec3) (sphereProductModel Unit) ∞
      (fun x : Vec3 ↦ sphereProductNormalize Unit (fun _ : Unit ↦ x))
      {x : Vec3 | x ≠ 0} :=
    (contMDiffOn_sphereProductNormalize Unit).comp hc.contMDiff.contMDiffOn hMap
  exact (contMDiffOn_pi_iff.1 h) ()

@[simp] theorem normalizeSphere_inclusion (x : UnitSphere) :
    normalizeSphere (x : Vec3) = x := by
  exact congrFun (sphereProductNormalize_inclusion Unit (fun _ ↦ x)) ()

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- Normalize the original ambient product without reindexing any factor. -/
def fullAmbientNormalize (y : Ambient) : Target :=
  ((y.1.1, (normalizeSphere y.1.2.1, normalizeSphere y.1.2.2)),
    sphereProductNormalize D y.2)

theorem contMDiffOn_fullAmbientNormalize :
    ContMDiffOn 𝓘(ℝ, Ambient) Model ∞ fullAmbientNormalize
      (ambientSphereOpen (D := D)) := by
  have hp : ContMDiffOn 𝓘(ℝ, Ambient) 𝓘(ℝ, ℂ) ∞
      (fun y : Ambient ↦ y.1.1) (ambientSphereOpen (D := D)) :=
    contDiff_fst.fst.contMDiff.contMDiffOn
  have h₀ : ContMDiffOn 𝓘(ℝ, Ambient) (𝓡 2) ∞
      (fun y : Ambient ↦ normalizeSphere y.1.2.1) (ambientSphereOpen (D := D)) :=
    contMDiffOn_normalizeSphere.comp contDiff_fst.snd.fst.contMDiff.contMDiffOn
      (fun _ hy ↦ hy.1)
  have h₁ : ContMDiffOn 𝓘(ℝ, Ambient) (𝓡 2) ∞
      (fun y : Ambient ↦ normalizeSphere y.1.2.2) (ambientSphereOpen (D := D)) :=
    contMDiffOn_normalizeSphere.comp contDiff_fst.snd.snd.contMDiff.contMDiffOn
      (fun _ hy ↦ hy.2.1)
  have hD : ContMDiffOn 𝓘(ℝ, Ambient) (sphereProductModel D) ∞
      (fun y : Ambient ↦ sphereProductNormalize D y.2) (ambientSphereOpen (D := D)) :=
    (contMDiffOn_sphereProductNormalize D).comp contDiff_snd.contMDiff.contMDiffOn
      (fun _ hy ↦ hy.2.2)
  exact (hp.prodMk (h₀.prodMk h₁)).prodMk hD

@[simp] theorem fullAmbientNormalize_inclusion (x : Target) :
    fullAmbientNormalize (incl x) = x := by
  simp only [fullAmbientNormalize, cobordismFixedBoundary_fullAmbientInclusion,
    cobordismFixedBoundary_prodAmbient_apply, cobordismFixedBoundary_sphereInclusion,
    cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding,
    normalizeSphere_inclusion, sphereProductNormalize_inclusion,
    SmoothEmbedding.coe_id, id_eq]

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
