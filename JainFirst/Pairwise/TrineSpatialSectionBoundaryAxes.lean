module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Pairwise.TrineSpatialCompactTubeGeometry
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Fixed physical spanning columns for both genuine trine strip traces

The lower three directions are one simultaneous rotation of all spheres;
the upper three are independent rotations around the fixed vertical axes.
Every actual boundary tangent has these ambient physical coordinates.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp LieAlgebra.Orthogonal
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "R³" => (Fin 3 → ℝ)
local notation "Raw" => (Fin 3 → R³)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "dι" => (mfderiv I₃ Iₐ trineSpatialInclusion)

/-- Three fixed real parameters for the instantaneous boundary rotations. -/
def trineSpatialBoundaryAxes (b : Bool) : R³ →ₗ[ℝ] Raw :=
  if b then LinearMap.pi fun i ↦
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).smulRight (Pi.single (2 : Fin 3) (1 : ℝ))
  else LinearMap.pi fun _ ↦ LinearMap.id

private theorem trineSpatialBoundaryAxes_vertical (a : Raw) (ha : ∀ i, a i 0 = 0 ∧ a i 1 = 0) :
    trineSpatialBoundaryAxes true (fun i ↦ a i 2) = a := by
  funext i j
  fin_cases j
  · simp [trineSpatialBoundaryAxes, (ha i).1]
  · simp [trineSpatialBoundaryAxes, (ha i).2]
  · simp [trineSpatialBoundaryAxes]

/-- The literal simultaneous lower or factorwise upper infinitesimal rotations
as a smooth finite family of physical velocity maps. -/
def trineSpatialBoundaryVelocity (b : Bool) (x : Ambient) : R³ →L[ℝ] Ambient :=
  (LinearMap.pi fun i ↦
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    e.symm.toLinearEquiv.toLinearMap.comp
      ((crossProduct.flip (ofLp (x i))).comp
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ R³) i).comp (trineSpatialBoundaryAxes b)))).toContinuousLinearMap

theorem trineSpatialBoundaryVelocity_apply (b : Bool) (x : Ambient) (a : R³) (i : Fin 3) :
    trineSpatialBoundaryVelocity b x a i = toLp 2 (trineSpatialBoundaryAxes b a i ⨯₃ ofLp (x i)) := rfl

theorem contDiff_trineSpatialBoundaryVelocity (b : Bool) :
    ContDiff ℝ ∞ (trineSpatialBoundaryVelocity b) := by
  apply contDiff_clm_apply_iff.2
  intro a
  let c : Ambient := fun i ↦ toLp 2 (trineSpatialBoundaryAxes b a i)
  have he : (fun x : Ambient ↦ trineSpatialBoundaryVelocity b x a) =
      fun x ↦ spatialAmbientHeightField (Fin 3) c x := by
    funext x i
    rw [trineSpatialBoundaryVelocity_apply]
    change toLp 2 (trineSpatialBoundaryAxes b a i ⨯₃ ofLp (x i)) = toLp 2
      (((soThreeEquiv ℝ (ofLp (c i))) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ofLp (x i))
    rw [show ofLp (c i) = trineSpatialBoundaryAxes b a i from rfl, coe_soThreeEquiv,
      crossProductMatrix_mulVec]
  rw [he]
  exact (spatialAmbientHeightField (Fin 3) c).contDiff

private theorem trineSpatialInclusion_derivative_raw (x : TrineProduct) (v : TangentSpace I₃ x)
    (i : Fin 3) :
    ofLp ((dι x v) i) =
      trineSpatialIndexedRawTangent (toPi x) (mfderiv I₃ Iπ toPi x v) i := by
  rw [trineSpatialInclusion, mfderiv_comp_apply x
    ((sphereProductInclusion_contMDiff (Fin 3)).mdifferentiableAt (by simp))
    (contMDiff_toPi.mdifferentiableAt (by simp)), sphereProductInclusion_mfderiv_apply]
  rfl

/-- The differential of the true physical inclusion is injective, by the
actual radial retraction on the three-sphere product. -/
theorem trineSpatialInclusion_derivative_injective (x : TrineProduct) : Injective (dι x) := by
  have hn := (contMDiffOn_trineSpatialNormalize.contMDiffAt
    ((sphereProductAmbientOpen (Fin 3)).isOpen.mem_nhds (trineSpatialInclusion_mem_ambientOpen x))).mdifferentiableAt
    (by simp)
  have hi := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := x)
  have he : trineSpatialNormalize ∘ trineSpatialInclusion = id :=
    funext trineSpatialNormalize_inclusion
  have hd := (hn.hasMFDerivAt.comp x hi.hasMFDerivAt).mfderiv
  rw [he, mfderiv_id] at hd
  apply Function.LeftInverse.injective (g := mfderiv Iₐ I₃ trineSpatialNormalize (trineSpatialInclusion x))
  intro v
  exact (DFunLike.congr_fun hd v).symm

/-- Every actual physical boundary tangent is a velocity of a fixed
compatible axis in the genuine original frame. -/
theorem trineSpatialTangentAt_exists_boundaryAxes (b : Bool) (x : TrineProduct)
    (v : TangentSpace I₃ x) (hv : (trineArcBrane b).TangentAt x v) :
    ∃ a : R³, trineSpatialBoundaryVelocity b (trineSpatialInclusion x) a = dι x v := by
  let y := toPi x
  let w := mfderiv I₃ Iπ toPi x v
  let z := trineSpatialIndexedRawTangent y w
  have hAxes : ∃ a : R³, trineSpatialBoundaryAxes b a =
      trineSpatialBlendedAxis (if b then 1 else 0) (fun i ↦ ofLp (y i : Vec3)) z := by
    cases b
    · obtain ⟨a, ha⟩ := trineSpatialAxis_of_lowerTangent x v hv
      exact ⟨a, ha.symm⟩
    · let a := trineSpatialBlendedAxis 1 (fun i ↦ ofLp (y i : Vec3)) z
      exact ⟨fun i ↦ a i 2, trineSpatialBoundaryAxes_vertical a
        (trineSpatialAxis_of_upperTangent x v hv)⟩
  obtain ⟨a, ha⟩ := hAxes
  refine ⟨a, ?_⟩
  funext i
  apply ofLp_injective (p := 2)
  rw [trineSpatialBoundaryVelocity_apply, trineSpatialInclusion_derivative_raw, ha]
  change ofLp (toLp 2 (_ ⨯₃ ofLp (y i : Vec3))) = z i
  rw [ofLp_toLp]
  exact trineSpatialBlendedAxis_cross (if b then 1 else 0) y w i

end JainFirst.Pairwise.TrineAmbient
