module

public import JainFirst.Native.BlockCEnergy
public import JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Descent of the V2 full block building accounting

The full building carrier retains every component. Its actual energy, integral
class and number of edges descend through geometric reparametrizations and their
equivalence closure. This proves only `FullBuildingRealization`; stable extraction,
the geometry of convergence and the exhaustive boundary are separate obligations.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {t : ℝ}
  (D : NativeInterface.Geometry (form := sphereProductForm (Fin 3))
    (stripLabels (TiltedTorus.vertexTorus t) trine))

/-- V2's full-building accounting descends on the actual block ambient space and labels.
This does not assert that a native strip sequence has a limiting building. -/
theorem fullBuilding_realization :
    NativeInterface.V2.FullBuildingRealization D
      (fun _ ↦ potentialProductStructure (Fin 3)) := by
  intro b c h
  change Relation.EqvGen (NativeInterface.V2.BuildingReparametrizes D
    (fun _ ↦ potentialProductStructure (Fin 3))) b c at h
  induction h with
  | rel b c h =>
      obtain ⟨e, _, h⟩ := h
      obtain ⟨_, _, _, _, _, _, _, _, he, hc⟩ := h
      refine ⟨he, hc, ?_⟩
      have hn := Fintype.card_congr e
      simp only [Fintype.card_fin] at hn
      omega
  | refl b => exact ⟨rfl, rfl, rfl⟩
  | symm b c _ h => exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | trans b c d _ _ hbc hcd =>
      exact ⟨hbc.1.trans hcd.1, hbc.2.1.trans hcd.2.1, hbc.2.2.trans hcd.2.2⟩

end JainFirst.Native.Slice.Block
