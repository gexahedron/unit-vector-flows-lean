module

public import JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
public import JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.V2.Perturbations

/-! The selected graph data and their literal source pullback satisfy the unary
quotient correspondence on the actual compact graph branes. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable (pair : Option Floer.V2.Label → Option Floer.V2.Label →
    StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b)
    (Floer.V2.decoratedLabels G a) (Floer.V2.decoratedLabels G b) → ZMod 2)
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → (Dart E → UnitSphere) → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))) 𝓘(ℝ) ∞
    (fun p : A × ℂ × (Dart E → UnitSphere) ↦ η r p.1 p.2.1 p.2.2 v))
  (parameter : A)

local notation "O" => Floer.V2.Label
local notation "L" => Floer.V2.decoratedLabels G
local notation "Selected" =>
  blockSeedParameterGeometry η hη (blockFloerGeometry pair J hJ degree) parameter
local notation "Source" => Floer.V2.pullbackGeometry (Selected) (some : O → Option O)

include φ in
private theorem selectedGraph_brane_isClosed (a : Option O) : IsClosed (L a) := by
  change IsClosed (Floer.V2.graphLabels G (Floer.V2.decoration a))
  rw [← graphBranes_support G φ (Floer.V2.decoration a)]
  exact (graphBranes_embedded G φ (Floer.V2.decoration a)).2.2.isClosed

include φ in
/-- All native decorated unary fibres use the original selected pair data and
the actual signed polygon and strip classes. -/
theorem selectedGraph_unaryStripRealization (a b : Option O) :
    UnaryStripRealization (Selected) a b := by
  apply unaryStripRealization_of_actualMarkedData (Selected) a b _ canonicalDomain
    (selectedGraph_brane_isClosed G φ a) (selectedGraph_brane_isClosed G φ b)
  intro d
  rw [blockSeedParameterGeometry_unaryMarkedData]
  exact blockFloerGeometry_unaryMarkedData pair J hJ degree ![a,b] d

include φ in
/-- The same realization on the literal source pullback used by the global
weighted category. -/
theorem selectedGraph_sourceUnaryStripRealization (a b : O) :
    UnaryStripRealization (Source) a b := by
  apply unaryStripRealization_of_actualMarkedData (Source) a b _ canonicalDomain
    (selectedGraph_brane_isClosed G φ (some a)) (selectedGraph_brane_isClosed G φ (some b))
  intro d
  exact blockSeedPullbackGeometry_unaryMarkedData pair J hJ degree η hη some a b parameter d

end JainFirst.NativeInterface.V2
