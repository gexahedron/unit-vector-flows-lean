module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonAxes
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-! Ambient form and actual first variation of the finite graph polygon tube. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)

local notation "R³" => (Fin 3 → ℝ)
local notation "DartIndex" => Dart E
local notation "Target" => (DartIndex → UnitSphere)
local notation "Raw" => (DartIndex → R³)
local notation "Iₛ" => sphereProductModel DartIndex

/-- A globally smooth ambient formula for the actual brane-adapted graph tube. -/
def graphPolygonAmbientTube (weights : ι → ℝ) (x v : Raw) (d : DartIndex) : Vec3 :=
  sphereAxisAmbient (graphPolygonAxes G φ labels weights x v d) 1 (toLp 2 (x d))

theorem contDiff_graphPolygonAmbientTube :
    ContDiff ℝ ∞
      (fun z : (ι → ℝ) × (Raw × Raw) ↦ graphPolygonAmbientTube G φ labels z.1 z.2.1 z.2.2) := by
  apply contDiff_pi.2
  intro d
  let Z := (ι → ℝ) × (Raw × Raw)
  let read := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : DartIndex ↦ R³) d
  let model := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hA : ContDiff ℝ ∞ (fun z : Z ↦ graphPolygonAxes G φ labels z.1 z.2.1 z.2.2 d) :=
    read.contDiff.comp (contDiff_graphPolygonAxes G φ labels)
  have hx : ContDiff ℝ ∞ (fun z : Z ↦ model.symm (z.2.1 d)) :=
    model.symm.contDiff.comp (read.contDiff.comp (contDiff_fst.comp contDiff_snd))
  exact contDiff_sphereAxisAmbient.comp ((hA.prodMk (contDiff_const (c := (1 : ℝ)))).prodMk hx)

theorem graphPolygonAmbientTube_eq_fibreTube (weights : ι → ℝ)
    (x : Target) (v : TangentSpace Iₛ x) (d : DartIndex) :
    graphPolygonAmbientTube G φ labels weights (fun i ↦ ofLp (x i : Vec3)) (dartRawTangent x v) d =
      (graphPolygonFibreTube G φ labels weights x v d : Vec3) := by
  rw [graphPolygonAmbientTube, toLp_ofLp, graphPolygonFibreTube]
  exact sphereAxisAmbient_eq_graphAxisRotation _ _ _ _

private theorem dartRawTangent_smul (x : Target) (v : TangentSpace Iₛ x) (a : ℝ) :
    dartRawTangent x (a • v) = a • dartRawTangent x v := by
  funext d
  let L := mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) (x d)
  change ofLp (L (a • v d)) = a • ofLp (L (v d))
  rw [L.map_smul, ofLp_smul]

/-- The graph tube induces the original tangent at zero, for every choice of
the finite side weights. -/
theorem hasDerivAt_graphPolygonFibreTube_zero (weights : ι → ℝ)
    (x : Target) (v : TangentSpace Iₛ x) (d : DartIndex) :
    HasDerivAt (fun a : ℝ ↦ ofLp (graphPolygonFibreTube G φ labels weights x (a • v) d : Vec3))
      (dartRawTangent x v d) 0 := by
  let A := graphPolygonAxes G φ labels weights (fun i ↦ ofLp (x i : Vec3)) (dartRawTangent x v)
  have h := hasDerivAt_graphAxisRotation_coordinate_zero A x d
  have hA : A d ⨯₃ ofLp (x d : Vec3) = dartRawTangent x v d :=
    graphPolygonAxes_cross G φ labels weights x v d
  rw [hA] at h
  convert h using 1
  funext a
  rw [graphPolygonFibreTube, dartRawTangent_smul, graphPolygonAxes_smul,
    graphAxisRotation_smul_axis, one_mul]

end JainFirst.Floer.V4
