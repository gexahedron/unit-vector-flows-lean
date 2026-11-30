module

public import JainFirst.Floer.V4.PairExistence.StationaryStripIsolation
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeStationaryRegularity
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeStationaryRegularity
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart

/-! Each genuine stationary solution of the selected height Hamiltonian
graph pair is isolated in its actual compact-open strip topology. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)

/-- Isolation uses the proved nondegeneracy of the same height Hamiltonian.
The compatible family is the actual one in the strip equation. -/
theorem roundGraphRelative_isOpen_singleton_chordStationaryStrip
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) (g : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)) :
    IsOpen ({chordStationaryStrip (pair X Y) g} : Set (Strip (pair X Y) g g)) := by
  let : (B X).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration X)
  let : (B Y).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration Y)
  let : IsManifold (B X).model ∞ (B X).carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let : IsManifold (B Y).model ∞ (B Y).carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  have hX : range (B X).embedding = L X := NativeInterface.V2.graphBranes_support G φ (V2.decoration X)
  have hY : range (B Y).embedding = L Y := NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)
  have h : ∀ a : HamiltonianChord (I := modelS) (pair X Y)
        (range (B X).embedding) (range (B Y).embedding),
      IsOpen ({chordStationaryStrip (pair X Y) a} : Set (Strip (pair X Y) a a)) :=
    isOpen_singleton_chordStationaryStrip (pair X Y) (sphereProductForm_isSymplectic (Dart E))
      (roundGraphRelativePair_nativeNondegeneracy G φ pair hH X Y)
  rw [hX,hY] at h
  exact h g

end JainFirst.Floer.V4
