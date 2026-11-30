module

public import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
public import JainFirst.Floer.V4.PairExistence.GraphAxisConjugation
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-! A finite family of labelled edges can use one common sphere-product fibre
map. The radial correction to an axis can change with the side while keeping
the actual tangent velocity at its centre. -/

@[expose] public noncomputable section

open Finset Function Matrix Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {V E ι : Type} [Fintype V] [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)

local notation "R³" => (Fin 3 → ℝ)
local notation "DartIndex" => Dart E
local notation "Target" => (DartIndex → UnitSphere)
local notation "Raw" => (DartIndex → R³)
local notation "Iₛ" => sphereProductModel DartIndex

/-- Blend the radial corrections of the chosen brane axes into a fibre rotation. -/
def graphPolygonAxes (edgeWeights : ι → ℝ) (x v : Raw) : Raw :=
  (1 - ∑ i, edgeWeights i) • graphBraneRotationAxis G φ .edge x v +
    ∑ i, edgeWeights i • graphBraneRotationAxis G φ (V2.decoration (labels i)) x v

omit [Fintype V] in
theorem contDiff_graphPolygonAxes :
    ContDiff ℝ ∞ (fun z : (ι → ℝ) × (Raw × Raw) ↦ graphPolygonAxes G φ labels z.1 z.2.1 z.2.2) := by
  let W := (ι → ℝ) × (Raw × Raw)
  have hWeight (i : ι) : ContDiff ℝ ∞ (fun z : W ↦ z.1 i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp contDiff_fst
  have hsum : ContDiff ℝ ∞ (fun z : W ↦ ∑ i, z.1 i) :=
    ContDiff.sum fun i _ ↦ hWeight i
  have hA (a : V2.Label) :
      ContDiff ℝ ∞ (fun z : W ↦ graphBraneRotationAxis G φ a z.2.1 z.2.2) :=
    (contDiff_graphBraneRotationAxis G φ a).comp contDiff_snd
  exact ((contDiff_const.sub hsum).smul (hA .edge)).add
    (ContDiff.sum fun i _ ↦ (hWeight i).smul (hA (V2.decoration (labels i))))

omit [Fintype V] in
theorem graphPolygonAxes_cross (edgeWeights : ι → ℝ) (x : Target) (v : TangentSpace Iₛ x) (d : DartIndex) :
    graphPolygonAxes G φ labels edgeWeights (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v) d ⨯₃
      ofLp (x d : Vec3) = dartRawTangent x v d := by
  simp only [graphPolygonAxes, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, graphBraneRotationAxis_cross]
  rw [← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul]

omit [Fintype V] [Fintype E] in
theorem graphPolygonAxes_smul (edgeWeights : ι → ℝ) (x v : Raw) (t : ℝ) :
    graphPolygonAxes G φ labels edgeWeights x (t • v) = t • graphPolygonAxes G φ labels edgeWeights x v := by
  simp only [graphPolygonAxes, graphBraneRotationAxis_smul, smul_add, Finset.smul_sum]
  rw [smul_comm (1 - ∑ i, edgeWeights i) t]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm (edgeWeights i) t _

omit [Fintype V] [Fintype E] in
theorem graphPolygonAxes_at_side (edgeWeights : ι → ℝ) (i : ι)
    (h₁ : edgeWeights i = 1) (h₀ : ∀ j, j ≠ i → edgeWeights j = 0) (x v : Raw) :
    graphPolygonAxes G φ labels edgeWeights x v = graphBraneRotationAxis G φ (V2.decoration (labels i)) x v := by
  classical
  have hSum : ∑ j, edgeWeights j = 1 :=
    (Finset.sum_eq_single i (fun j _ hji ↦ h₀ j hji) (fun hi ↦ (hi (mem_univ i)).elim)).trans h₁
  rw [graphPolygonAxes, hSum, sub_self, zero_smul, zero_add, Finset.sum_eq_single i]
  · rw [h₁, one_smul]
  · intro j _ hji
    rw [h₀ j hji, zero_smul]
  · simp

/-- The genuine finite polygon fibre rotation at a target point. -/
def graphPolygonFibreTube (edgeWeights : ι → ℝ) (x : Target) (v : TangentSpace Iₛ x) : Target :=
  graphAxisRotation (graphPolygonAxes G φ labels edgeWeights
    (fun j ↦ ofLp (x j : Vec3)) (dartRawTangent x v)) 1 x

omit [Fintype V] in
theorem graphPolygonFibreTube_zero (edgeWeights : ι → ℝ) (x : Target) :
    graphPolygonFibreTube G φ labels edgeWeights x 0 = x := by
  have hRaw : dartRawTangent x (0 : TangentSpace Iₛ x) = (0 : Raw) := by
    funext j
    change ofLp (mvfderiv (𝓡 2) (fun y : UnitSphere ↦ (y : Vec3)) (x j) 0) = 0
    rw [map_zero, ofLp_zero]
  have hz : graphPolygonAxes G φ labels edgeWeights (fun j ↦ ofLp (x j : Vec3)) (0 : Raw) = 0 := by
    have h := graphPolygonAxes_smul G φ labels edgeWeights (fun j ↦ ofLp (x j : Vec3))
      (0 : Raw) 0
    simpa only [zero_smul] using h
  rw [graphPolygonFibreTube, hRaw, hz]
  exact graphAxisRotation_zero_axis 1 x

/-- When an actual boundary coefficient selects its side, the nonlinear tube
through every actual tangent to that brane lies in precisely that support. -/
theorem graphPolygonFibreTube_mem_side (edgeWeights : ι → ℝ) (i : ι)
    (h₁ : edgeWeights i = 1) (h₀ : ∀ j, j ≠ i → edgeWeights j = 0)
    (x : Target) (v : TangentSpace Iₛ x)
    (hx : x ∈ V2.decoratedLabels G (labels i))
    (hv : (NativeInterface.V2.graphBranes G φ (V2.decoration (labels i))).TangentAt x v) :
    graphPolygonFibreTube G φ labels edgeWeights x v ∈ V2.decoratedLabels G (labels i) := by
  rw [graphPolygonFibreTube, graphPolygonAxes_at_side G φ labels edgeWeights i h₁ h₀]
  exact graphAxisRotation_mem_graphLabels G φ _ _
    (graphBraneRotationAxis_compatible_of_tangentAt G φ _ x v hv) 1 x hx

end JainFirst.Floer.V4
