module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Normalization on the invariant ambient domain of the identity chart

The relative shear changes only the planar coordinate.  Radial normalization
of all actual sphere coordinates therefore gives a fixed smooth retraction
on the shear-invariant domain.  It uses the original grouping of the two
explicit spheres and the remaining sphere product.  The temporary finite
sum index is only an implementation of the existing radial-normalization
theorem; the physical target and the state coordinates are not reindexed.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients

open Floer Floer.V4 JainFirst.Pairwise
  Pairwise.NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- Read the original spherical ambient slots in one finite product. -/
def sphereSlots (y : Ambient) : Sum Bool D → Vec3 :=
  Sum.elim (fun b ↦ if b then y.1.2.2 else y.1.2.1) y.2

theorem contDiff_sphereSlots : ContDiff ℝ ∞ (sphereSlots (D := D)) := by
  apply contDiff_pi.2
  intro d
  cases d with
  | inl b =>
      cases b
      · exact contDiff_fst.snd.fst
      · exact contDiff_fst.snd.snd
  | inr d => exact (contDiff_apply d).comp contDiff_snd

/-- The same slots of an original physical target point. -/
def spherePoints (x : Target) : Sum Bool D → UnitSphere :=
  Sum.elim (fun b ↦ if b then x.1.2.2 else x.1.2.1) x.2

theorem sphereSlots_inclusion (x : Target) :
    sphereSlots (incl x) = sphereProductInclusion (Sum Bool D) (spherePoints x) := by
  funext d
  cases d with
  | inl b => cases b <;> rfl
  | inr d => rfl

/-- Radial normalization preserves the planar component exactly. -/
def ambientNormalize (y : Ambient) : Target :=
  let n := sphereProductNormalize (Sum Bool D) (sphereSlots y)
  ((y.1.1, (n (Sum.inl false), n (Sum.inl true))), fun d ↦ n (Sum.inr d))

/-- Smoothness is obtained from the existing round sphere-product
normalization, restricted to the same invariant nonzero-coordinate set. -/
theorem contMDiffOn_ambientNormalize :
    ContMDiffOn 𝓘(ℝ, Ambient) Model ∞ (ambientNormalize (D := D))
      (ambientSphereOpen (D := D)) := by
  have hslots : MapsTo (sphereSlots (D := D)) (ambientSphereOpen (D := D))
      (sphereProductAmbientOpen (Sum Bool D) : Set (Sum Bool D → Vec3)) := by
    intro y hy d
    cases d with
    | inl b =>
        cases b
        · exact hy.1
        · exact hy.2.1
    | inr d => exact hy.2.2 d
  have hn : ContMDiffOn 𝓘(ℝ, Ambient) (sphereProductModel (Sum Bool D)) ∞
      (fun y ↦ sphereProductNormalize (Sum Bool D) (sphereSlots y))
      (ambientSphereOpen (D := D)) :=
    (contMDiffOn_sphereProductNormalize (Sum Bool D)).comp
      contDiff_sphereSlots.contMDiff.contMDiffOn hslots
  have hfalse : ContMDiffOn 𝓘(ℝ, Ambient) (𝓡 2) ∞
      (fun y ↦ sphereProductNormalize (Sum Bool D) (sphereSlots y) (Sum.inl false))
      (ambientSphereOpen (D := D)) :=
    (contMDiff_apply (i := Sum.inl false)).comp_contMDiffOn hn
  have htrue : ContMDiffOn 𝓘(ℝ, Ambient) (𝓡 2) ∞
      (fun y ↦ sphereProductNormalize (Sum Bool D) (sphereSlots y) (Sum.inl true))
      (ambientSphereOpen (D := D)) :=
    (contMDiff_apply (i := Sum.inl true)).comp_contMDiffOn hn
  have hrest : ContMDiffOn 𝓘(ℝ, Ambient) (sphereProductModel D) ∞
      (fun y d ↦ sphereProductNormalize (Sum Bool D) (sphereSlots y) (Sum.inr d))
      (ambientSphereOpen (D := D)) :=
    contMDiffOn_pi_iff.2 fun d ↦
      (contMDiff_apply (i := Sum.inr d)).comp_contMDiffOn hn
  exact (contDiff_fst.fst.contMDiff.contMDiffOn.prodMk (hfalse.prodMk htrue)).prodMk hrest

/-- Normalization is the identity on the complete original included target. -/
theorem ambientNormalize_leftInverse :
    LeftInverse (ambientNormalize (D := D)) incl := by
  intro x
  dsimp only [ambientNormalize]
  rw [sphereSlots_inclusion, sphereProductNormalize_inclusion]
  rfl

end JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients
