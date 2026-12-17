module

public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
public import JainFirst.Unconditional.OrderedLevels.Interfaces
public import JainFirst.Floer.NativeStripEmptySelected
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Nonempty principal extraction for the original ordinary-stage strips

At every stage of the same ordinary family, uniformly vanishing local mass
forces eventual stationarity of the actual compactified maps.  Consequently
an exhaustive selected family for nonstationary source strips is nonempty.
This applies to the already chosen profiles; no replacement extraction or
extra energy gap is postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s
local notation "hω" => sphereProductForm_isSymplectic D

/-- Vanishing local windows at an actual ordinary stage force the full
original maps to be stationary eventually, with equal exterior ends and
limiting original energy zero.  The protected empty stage is included. -/
theorem ordinaryStage_small_windows_eventually_stationary
    {axes : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    (u : ℕ → Strip (P.data s) input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hSmall : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      (u n).longitudinalWindowMass r 2 < η) :
    output = input ∧ Tendsto (fun n ↦ (u n).energy) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, SplitProduct.StationaryStrip (P.data s) (u n) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  exact nativeStrip_selected_empty_stationary
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D) hω
    (stageNondegenerate G φ axes F aL P s)
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm
    (ordinaryStage_chordInitial_discrete G φ P s) u hA hSmall

/-- Every exhaustive finite family for a bounded sequence of actual
nonstationary strips has positive length.  No properties of a replacement
profile family are used. -/
theorem ordinaryStage_exhaustive_centres_nonempty
    {axes : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip (P.data s) input output} {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} (c : Fin N → ℕ → ℝ) (hExhaust : LevelsExhaust u c) : 0 < N := by
  cases N with
  | zero =>
    have hSmall : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
        (u n).longitudinalWindowMass r 2 < η := by
      intro η hη
      obtain ⟨R, _, hR⟩ := hExhaust η hη
      filter_upwards [hR] with n hn r
      exact hn r (fun i ↦ i.elim0)
    obtain ⟨_, _, hStationary⟩ :=
      ordinaryStage_small_windows_eventually_stationary G φ P u hA hSmall
    obtain ⟨n, hn⟩ := hStationary.exists
    exact ((SplitProduct.stationaryStrip_iff_not_nonstationary (P.data s) (u n)).1 hn
      (hu n)).elim
  | succ N => exact Nat.succ_pos N

/-- A retained selected profile with no concentration is a genuinely
nonstationary original strip, by its actual essentiality clause. -/
theorem ordinaryStage_selected_profile_nonstationary_of_concentration_empty
    {axes : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip (P.data s) input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphCoefficients.ActualStageSelectedProfile G u c χ)
    (hZ : p.concentration = ∅) : p.strip.Nonstationary := by
  rcases p.essential with h | h
  · rw [hZ] at h
    exact (Finset.not_nonempty_empty h).elim
  · exact h

end JainFirst.Pairwise
