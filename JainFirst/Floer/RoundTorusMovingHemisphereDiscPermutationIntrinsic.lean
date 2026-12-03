module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPermutationGeometry
public import TauCeti.Geometry.Manifold.IsManifold.Pi
import all JainFirst.NativeInterface.V2.Data

/-! The permutation acts on the actual curved lower brane, including the
literal extended charts at its intrinsic evaluation points. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000

local notation "X" => (Fin 3 → UnitSphere)
local notation "C" => (Fin 3 → Circle)
local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))
local notation "E" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "P" => roundTorusMovingHemisphereDiscPermute
local notation "φ" => roundTorusMovingHemisphereDiscPermutation

/-- The intrinsically permuted lower embedding is the same literal brane. -/
theorem roundTorusMovingHemisphereDiscPermutation_embedding (σ : Equiv.Perm (Fin 3)) (a : C) :
    φ σ ((B).embedding a) = (B).embedding (P σ a) := by
  funext i
  rw [roundTorusMovingHemisphereDiscPermutation_apply,
    roundTorusMovingHemisphereDiscLower_embedding_apply,
    roundTorusMovingHemisphereDiscLower_embedding_apply]
  rfl

/-- Curved brane tangent equivalence under the actual differentiable map. -/
theorem roundTorusMovingHemisphereDiscPermutation_tangentAt (σ : Equiv.Perm (Fin 3))
    (x : X) (v : TangentSpace Iπ x) :
    (B).TangentAt (φ σ x) (mfderiv Iπ Iπ (φ σ) x v) ↔ (B).TangentAt x v := by
  have hmem : x ∈ (B).support ↔ φ σ x ∈ (B).support := by
    rw [roundTorusMovingHemisphereDiscLower_support]
    exact roundTorusMovingHemisphereDiscPermutation_mem σ x
  by_cases hx : x ∈ (B).support
  · obtain ⟨a, rfl⟩ := hx
    let w : E := mfderiv Iπ Iπ (φ σ) ((B).embedding a) v
    have hw (i : Fin 3) : w i = v (σ.symm i) :=
      roundTorusMovingHemisphereDiscPermutation_mfderiv σ ((B).embedding a) v i
    let χ (x : X) := (B).TangentAt x ((tangentSpaceCastModel Iπ x).symm w)
    change χ (φ σ ((B).embedding a)) ↔ _
    rw [roundTorusMovingHemisphereDiscPermutation_embedding σ a]
    change (B).TangentAt ((B).embedding (P σ a))
      ((tangentSpaceCastModel Iπ ((B).embedding (P σ a))).symm w) ↔ _
    have hT := roundTorusMovingHemisphereDiscLower_tangent (P σ a)
      ((tangentSpaceCastModel Iπ ((B).embedding (P σ a))).symm w)
    have hV := roundTorusMovingHemisphereDiscLower_tangent a v
    refine hT.trans (Iff.trans ?_ hV.symm)
    let D (b : Circle) := (mfderiv (𝓡 1) (𝓡 2)
      (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val) b).range
    change (∀ i, w i ∈ D (a (σ.symm i))) ↔ ∀ i, v i ∈ D (a i)
    constructor
    · intro h j
      have H := h (σ j)
      rw [hw, Equiv.symm_apply_apply] at H
      exact H
    · intro h j
      rw [hw]
      exact h (σ.symm j)
  · constructor
    · rintro ⟨a, ha, _⟩
      exact (hx (hmem.2 ⟨a, ha⟩)).elim
    · rintro ⟨a, ha, _⟩
      exact (hx ⟨a, ha⟩).elim

/-- The literal relabelling of the brane's real extended-chart model. -/
@[expose] def roundTorusMovingHemisphereDiscPermutationEvalLinear (σ : Equiv.Perm (Fin 3)) :
    V ≃L[ℝ] V where
  toFun := P σ
  invFun := P σ.symm
  left_inv x := funext fun i ↦ congrArg x (σ.symm_apply_apply i)
  right_inv x := funext fun i ↦ congrArg x (σ.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun _ ↦ continuous_apply _

local notation "L" => roundTorusMovingHemisphereDiscPermutationEvalLinear

/-- Membership in the true intrinsic chart domain is preserved. -/
theorem roundTorusMovingHemisphereDiscPermutation_extChartAt_mem (σ : Equiv.Perm (Fin 3))
    {a z : C} (hz : z ∈ (extChartAt LowerModel a).source) :
    P σ z ∈ (extChartAt LowerModel (P σ a)).source := by
  rw [TauCeti.extChartAt_pi] at hz ⊢
  intro j hj
  exact hz (σ.symm j) (mem_univ _)

/-- Coordinates are permuted in the actual extended chart, including the
base point; this is not an affine proxy for the brane evaluation. -/
theorem roundTorusMovingHemisphereDiscPermutation_extChartAt (σ : Equiv.Perm (Fin 3))
    (a z : C) : extChartAt LowerModel (P σ a) (P σ z) = L σ (extChartAt LowerModel a z) := by
  funext i
  change extChartAt LowerModel (P σ a) (P σ z) i = extChartAt LowerModel a z (σ.symm i)
  rw [TauCeti.extChartAt_pi_apply, TauCeti.extChartAt_pi_apply]
  rfl

/-- The exact equality needed for the centred evaluation clause. -/
theorem roundTorusMovingHemisphereDiscPermutation_centeredExtChartAt (σ : Equiv.Perm (Fin 3))
    (a z : C) : extChartAt LowerModel (P σ a) (P σ z) - extChartAt LowerModel (P σ a) (P σ a) =
      L σ (extChartAt LowerModel a z - extChartAt LowerModel a a) := by
  rw [map_sub, roundTorusMovingHemisphereDiscPermutation_extChartAt,
    roundTorusMovingHemisphereDiscPermutation_extChartAt]

end JainFirst.NativeInterface.V2
