module

public import JainFirst.Floer.V2.GraphCountConstruction
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application

/-!
# Geometric hypotheses for the selected small-energy estimates

The four decorated labels use the existing graph brane presentations.
These accessors let the boundary and strip estimates use the literal carrier,
its smooth model, and its embedding into the product of round spheres.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer NativeInterface.V2

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "B" X => graphBranes G φ (V2.decoration X)

/-- The carrier of each selected embedding is compact. -/
theorem selectedBrane_compactSpace (X : Option V2.Label) : CompactSpace (B X).carrier := by
  obtain ⟨_, hEmbedding, hSupport⟩ := graphBranes_embedded G φ (V2.decoration X)
  refine isCompact_univ_iff.mp (hEmbedding.isCompact_iff.mpr ?_)
  rw [image_univ]
  exact hSupport

theorem selectedBrane_isManifold (X : Option V2.Label) :
    IsManifold (B X).model ∞ (B X).carrier :=
  (Floer.V4.graphBranes_valid G φ (V2.decoration X)).1

theorem selectedBrane_boundaryless (X : Option V2.Label) : (B X).model.Boundaryless :=
  Floer.V4.graphBrane_model_boundaryless G φ (V2.decoration X)

theorem selectedBrane_finiteDimensional (X : Option V2.Label) :
    FiniteDimensional ℝ (B X).modelSpace :=
  inferInstance

/-- The embedding has exactly the boundary set of the decorated geometry. -/
theorem selectedBrane_range (X : Option V2.Label) :
    range (B X).embedding = V2.decoratedLabels G X :=
  graphBranes_support G φ (V2.decoration X)

theorem selectedBrane_isLagrangianEmbedding (X : Option V2.Label) :
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      (B X).model (B X).embedding :=
  Floer.V4.graphLagrangianObligation G φ (V2.decoration X)

end JainFirst.Unconditional.Extraction.SmallEnergy
