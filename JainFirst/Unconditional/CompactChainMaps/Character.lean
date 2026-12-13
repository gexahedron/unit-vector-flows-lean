module

public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation

/-! Multiplicativity of the installed trace-end evaluation in the analytic upper support. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section CompactPhysical

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hSmall : R < 1 / 8) (edge : E) (i : Finset E × Bool)

local notation "Target" => Ambient E
local notation "Form" => sphereProductForm (Dart E)
local notation "Label" => nativeTraceEndUpperSupport hR hSmall edge i

theorem compactPhysicalClassWeight_add {k : Type} [Field k] (f : E → kˣ)
    {U : Set Target} (hU : U = Label)
    (A B : ↥(PolygonClass (TopCat.of Target) (stripLabels G.vertexConstraint U))) :
    (compactPhysicalClassWeight G φ hR hSmall edge i f hU (A + B) : k) =
      (compactPhysicalClassWeight G φ hR hSmall edge i f hU A : k) *
        (compactPhysicalClassWeight G φ hR hSmall edge i f hU B : k) := by
  unfold compactPhysicalClassWeight
  rw [map_add,map_add,map_add,neg_add]
  simp only [stripWeight,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,Units.val_mul]

end CompactPhysical

end JainFirst.Unconditional.ContinuationBoundaryWeights
