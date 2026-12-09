module

public import JainFirst.PaperFaithful.Pearl.NativeSelfChordCaps
public import JainFirst.NativeInterface.V2.Application
public import JainFirst.TrineTopology
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import all JainFirst.NativeInterface.V2.Application

/-! Every original graph self-chord has an actual continuous reference
cap, using its own graph brane and the full product ambient space. -/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)

omit [Fintype E] in
private theorem sphereDartProduct_simplyConnected : SimplyConnectedSpace Mₛ := by
  let : SimplyConnectedSpace UnitSphere := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  refine simply_connected_iff_paths_homotopic'.2 ⟨inferInstance,?_⟩
  intro x y p q
  let pᵢ (i : D) := p.map (continuous_apply i)
  let qᵢ (i : D) := q.map (continuous_apply i)
  let H (i : D) := Classical.choice (SimplyConnectedSpace.paths_homotopic (pᵢ i) (qᵢ i))
  exact ⟨{
    toHomotopy := {
      toFun := fun z i ↦ H i z
      continuous_toFun := continuous_pi (fun i ↦ (H i).continuous)
      map_zero_left := fun t ↦ funext (fun i ↦ (H i).toHomotopy.apply_zero t)
      map_one_left := fun t ↦ funext (fun i ↦ (H i).toHomotopy.apply_one t) }
    prop' := fun s t ht ↦ funext (fun i ↦ (H i).eq_fst s ht) }⟩

include φ in
/-- The actual vertex, edge and torus supports are path connected, by
their continuous product brane parametrizations. -/
theorem isPathConnected_graphLabels (a : V2.Label) : IsPathConnected (V2.graphLabels G a) := by
  let : SimplyConnectedSpace UnitSphere := simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let B := graphBranes G φ a
  let : PathConnectedSpace B.carrier := by
    cases a <;> dsimp [B,graphBranes] <;> infer_instance
  rw [← graphBranes_support G φ a]
  change IsPathConnected (range B.embedding)
  exact isPathConnected_range (graphBranes_embedded G φ a).1.continuous

include φ in
/-- The actual selected graph self-pair admits a fixed continuous
reference cap at each generator of its chosen Hamiltonian. -/
def graphSelfChordReferenceCap
    (A : FloerGeometry (form := sphereProductForm D) (V2.graphLabels G))
    (a : V2.Label) (g : A.Generators a a) :
    SelfChordReferenceCap (V2.graphLabels G a) g.val g.property.1 g.property.2.1 := by
  let : SimplyConnectedSpace Mₛ := sphereDartProduct_simplyConnected (E := E)
  let : PathConnectedSpace (V2.graphLabels G a) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_graphLabels G φ a)
  exact nativeSelfChordReferenceCap A a g

end JainFirst.Floer.V4
