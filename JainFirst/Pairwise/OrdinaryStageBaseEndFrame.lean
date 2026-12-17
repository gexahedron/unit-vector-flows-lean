module

public import JainFirst.Pairwise.GraphVertexProductEndOperator
public import JainFirst.Pairwise.OrdinaryStageBaseEndTraces
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
import all TauCeti.Geometry.Manifold.RegularValue.Level
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineArcLabels

/-! The two original empty-stage trace planes, straightened by the actual
Hamiltonian flow, project to the native local trace planes at the same ends. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights NativeInterface.V2
open JainFirst.Unconditional.PSS GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)
local notation "IU" => nativeStageModel (∅ : Finset E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "W" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((EuclideanSpace ℝ (Fin 2)) ×
  ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))))
local notation "B" => trineArcBrane
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

variable (D : V → StripData trineProductForm)
local notation "A" => vertexProductStripData G φ D

/-- Literal graph lower trace in the canonical initial-flow frame. -/
def baseLowerFlowPlane (a : V → TrineLevel) : Submodule ℝ W :=
  (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) a).range

/-- Literal graph upper trace, transported back by the actual time-one map. -/
def baseUpperFlowPlane (x : Dart E → UnitSphere) (b : NativeStageCarrier (∅ : Finset E)) :
    Submodule ℝ W :=
  (mfderiv IU Iₛ (nativeStageParam ∅) b).range.map
    (chordFlowTangentTransport A hσ x 1).symm.toLinearMap

/-- The selected local lower trace in its initial flow frame. -/
def baseLocalLowerFlowPlane (a : (B false).carrier) : Submodule ℝ Z :=
  (mfderiv (B false).model I₃ (B false).embedding a).range

/-- The original local upper trace, transported by the same local datum. -/
def baseLocalUpperFlowPlane (v : V) (x : Dart E → UnitSphere) (b : (B true).carrier) :
    Submodule ℝ Z :=
  (mfderiv (B true).model I₃ (B true).embedding b).range.map
    (chordFlowTangentTransport (D v) ambientForm_nondegenerate
      (toTuple (blockRestrict e v x)) 1).symm.toLinearMap

omit [DecidableEq E] in
/-- The native lower plane maps into the native local lower plane, with
no replacement of the actual trine inclusion. -/
theorem vertexEndRead_mapsTo_baseLowerFlowPlane (a : V → TrineLevel) (v : V) :
    MapsTo (vertexEndRead G φ v) (baseLowerFlowPlane G φ a)
      (baseLocalLowerFlowPlane (a v)) := by
  rintro w ⟨u,rfl⟩
  exact ⟨u v, base_vertex_trace_mfderiv_tuple G φ a v u⟩

/-- The native upper plane maps into the actual local transported upper
plane. This is the boundary condition of the local end operator at time one. -/
theorem vertexEndRead_mapsTo_baseUpperFlowPlane (x : Dart E → UnitSphere)
    (b : NativeStageCarrier (∅ : Finset E)) (v : V) :
    MapsTo (vertexEndRead G φ v) (baseUpperFlowPlane G φ D x b)
      (baseLocalUpperFlowPlane G φ D v x (baseStageTrineUpper G φ b v)) := by
  rintro w ⟨z,⟨u,rfl⟩,rfl⟩
  let L := chordFlowTangentTransport (D v) ambientForm_nondegenerate
    (toTuple (blockRestrict e v x)) 1
  let z' := mfderiv IU Iₛ (nativeStageParam (∅ : Finset E)) b u
  refine ⟨vertexEndRead G φ v z', ⟨_,base_stage_trace_mfderiv_tuple G φ b v u⟩,?_⟩
  exact (vertexEndRead_chordFlowTangentTransport_symm G φ D x v 1 z').symm

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseLowerFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseLowerFlowPlane

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseUpperFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseUpperFlowPlane

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseLocalLowerFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseLocalLowerFlowPlane

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseLocalUpperFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseLocalUpperFlowPlane

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.vertexEndRead_mapsTo_baseLowerFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.vertexEndRead_mapsTo_baseLowerFlowPlane

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.vertexEndRead_mapsTo_baseUpperFlowPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.vertexEndRead_mapsTo_baseUpperFlowPlane
