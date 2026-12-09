module

public import JainFirst.NativeStripAnalyticEnergyGap
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeStationaryRegularity
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.NativeInterface.V2.Application

/-! # A uniform physical energy gap for the actual relative graph pair -/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

/-- Every nonstationary solution for the chosen actual pair has a uniformly
positive physical Floer energy, with the gap chosen before the two chords.
Only equality of the chosen height Hamiltonian is used here. -/
theorem exists_roundGraphRelative_nativeStrip_energyGap
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) :
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y))
      (u : Strip (I := modelS) (pair X Y) input output), u.Nonstationary → η ≤ u.energy := by
  let : (B X).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration X)
  let : (B Y).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration Y)
  let : CompactSpace (B X).carrier := compact_graphBrane_carrier G φ (V2.decoration X)
  let : CompactSpace (B Y).carrier := compact_graphBrane_carrier G φ (V2.decoration Y)
  let : IsManifold (B X).model ∞ (B X).carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let : IsManifold (B Y).model ∞ (B Y).carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  have hX : range (B X).embedding = L X := NativeInterface.V2.graphBranes_support G φ (V2.decoration X)
  have hY : range (B Y).embedding = L Y := NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)
  have hf : Finite (HamiltonianChord (I := modelS) (pair X Y) (range (B X).embedding) (range (B Y).embedding)) := by
    rw [hX, hY]
    exact @Finite.of_fintype _ (roundGraphRelativePairGenerators G φ pair hH X Y)
  have h := exists_hamiltonianStrip_analytic_energyGap (pair X Y)
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    (sphereProductForm_isSymplectic (Dart E))
    (roundGraphRelativePair_nativeNondegeneracy G φ pair hH X Y) hf
  rwa [hX, hY] at h

end JainFirst.Floer.V4
