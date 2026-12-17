module

public import JainFirst.NativeStripPrincipalLevel
public import JainFirst.GraphNativeStripConcentration
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

/-! # The actual filled principal level for the selected graph pair -/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "ω" => sphereProductForm (Dart E)
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

include φ in
/-- This statement applies to any chosen graph pair with its distinct
actual chord type finite, including the relative generic pair. The
principal level uses exactly that supplied pair and its own end chords. -/
theorem exists_graphNativeStrip_principal_level (P : StripData ω)
    (X Y : Option V2.Label) (hFinite : Finite (HamiltonianChord P (L X) (L Y))) :
    ∃ δ > 0, ∀ {input output : HamiltonianChord P (L X) (L Y)}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P (L X) (L Y))
        (v : Strip P input' output'),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v.complexMap atTop
          (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (chordFlowStraightenedStrip
          (sphereProductForm_isSymplectic (Dart E)) (u (σ n))).complexMap)
          (chordFlowStraightenedStrip (sphereProductForm_isSymplectic (Dart E)) v).complexMap atTop
          (complexStrip \ ↑Z) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
          ‖fderivWithin ℝ (sphereProductInclusion (Dart E) ∘ (chordFlowStraightenedStrip
            (sphereProductForm_isSymplectic (Dart E)) (u (σ n))).complexMap) complexStrip z‖ ≤ C) ∧
        v.energy ≤ A ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          Tendsto (fun n ↦ ∫ z in K, (u (σ n)).complexDensity z) atTop
            (𝓝 (∫ z in K, v.complexDensity z)) := by
  let : (B X).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration X)
  let : (B Y).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration Y)
  let : CompactSpace (B X).carrier := compact_graphBrane_carrier G φ (V2.decoration X)
  let : CompactSpace (B Y).carrier := compact_graphBrane_carrier G φ (V2.decoration Y)
  let : IsManifold (B X).model ∞ (B X).carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let : IsManifold (B Y).model ∞ (B Y).carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  let hω := sphereProductForm_isSymplectic (Dart E)
  let : Finite (HamiltonianChord P (L X) (L Y)) := hFinite
  let : Finite (chordInitialPoints P (L X) (L Y)) :=
    Finite.of_equiv (HamiltonianChord P (L X) (L Y)) (chordInitialEquiv P hω.isNondegenerate)
  have hdisc := (Set.toFinite (chordInitialPoints P (L X) (L Y))).isDiscrete
  exact exists_hamiltonianStrip_principal_level P hω
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    (graphBranes_valid G φ (V2.decoration X)).2.1
    (graphBranes_valid G φ (V2.decoration Y)).2.1
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration X)).symm
    (NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)).symm hdisc

end JainFirst.Floer.V4
