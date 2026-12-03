module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductSection

/-! Read the actual round product Cauchy--Riemann expression componentwise,
using the literal manifold differential and actual given product frame. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 75000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "Iπ" => sphereProductModel (Fin 3)

private theorem mfderivWithin_sphereProduct_component (g : ℂ → Fin 3 → UnitSphere) {z : ℂ}
    (hz : z ∈ openDisc) (hg : ∀ i, MDifferentiableAt Iℝ (𝓡 2) (fun w : ℂ ↦ g w i) z)
    (v : TangentSpace Iℝ z) (i : Fin 3) :
    mfderivWithin Iℝ Iπ g closedDisc z v i =
      mfderivWithin Iℝ (𝓡 2) (fun w : ℂ ↦ g w i) closedDisc z v := by
  have hn : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  simp only [mfderivWithin_of_mem_nhds hn]
  rw [TauCeti.mfderiv_pi hg]
  rfl

/-- The round principal applied in the actual indexed target reads the
three literal factor residuals. Every derivative is the true native
within-disc derivative. -/
theorem roundTorusMovingHemisphereDiscIndexedPhysicalCR_component (g : ℂ → Fin 3 → UnitSphere) {z : ℂ}
    (hz : z ∈ openDisc) (hg : ∀ i, MDifferentiableAt Iℝ (𝓡 2) (fun w : ℂ ↦ g w i) z)
    (b : TangentSpace Iπ (g z) ≃L[ℝ] E) (d : Fin 3 → F ≃L[ℝ] F)
    (hframe : ∀ (v : E) (i : Fin 3), b v i = d i (v i)) (i : Fin 3) :
    roundDiscPhysicalResidual g z b (potentialProductStructure (Fin 3)) i =
      roundDiscPhysicalResidual (fun w : ℂ ↦ g w i) z (d i) TiltedTorus.sphereStructure := by
  let ν := (tangentSpaceCastModel Iℝ z).symm
  let A : E := mfderivWithin Iℝ Iπ g closedDisc z (ν Complex.I)
  let C : E := mfderivWithin Iℝ Iπ g closedDisc z (ν 1)
  let B : E := potentialProductStructure (Fin 3) (g z) C
  let w : E := A - B
  change b w i = _
  rw [hframe w i]
  change d i (A i - B i : F) = _
  have hB : B i = (TiltedTorus.sphereStructure (g z i) (C i) : F) :=
    roundTorusMovingHemisphereDiscPotentialStructure_apply (g z) C i
  have hA := mfderivWithin_sphereProduct_component g hz hg (ν Complex.I) i
  have hC := mfderivWithin_sphereProduct_component g hz hg (ν 1) i
  change A i = _ at hA
  change C i = _ at hC
  rw [hB, hA, hC, roundDiscPhysicalResidual]
  rfl

end JainFirst.NativeInterface.V2
