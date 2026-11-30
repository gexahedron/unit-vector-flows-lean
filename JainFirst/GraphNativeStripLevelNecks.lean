module

public import JainFirst.GraphNativeStripMovingCuts
public import JainFirst.NativeStripNeckAtChord
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.NativeInterface.V2.Application

/-! # Original Hamiltonian chord matching and total energy between extracted graph levels -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

private theorem graphNativeStrip_neck_at_chord
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) {input output : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)}
    (g h : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y))
    (u : ℕ → Strip (I := modelS) (pair X Y) input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (a b : ℕ → ℝ) (hab : ∀ᶠ n in atTop, a n < b n)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (u n).longitudinalWindowMass s 2 < ε)
    (hstart : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (a n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))))
    (hfinish : Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (b n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart)))) :
    g = h ∧ Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1,
      stripDensity (pair X Y) (u n).map z) atTop (𝓝 0) := by
  let : (B X).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration X)
  let : (B Y).model.Boundaryless := graphBrane_model_boundaryless G φ (V2.decoration Y)
  let : CompactSpace (B X).carrier := compact_graphBrane_carrier G φ (V2.decoration X)
  let : CompactSpace (B Y).carrier := compact_graphBrane_carrier G φ (V2.decoration Y)
  let : IsManifold (B X).model ∞ (B X).carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let : IsManifold (B Y).model ∞ (B Y).carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  have hX : range (B X).embedding = L X := NativeInterface.V2.graphBranes_support G φ (V2.decoration X)
  have hY : range (B Y).embedding = L Y := NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)
  let _ : Finite (HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)) :=
    @Finite.of_fintype _ (roundGraphRelativePairGenerators G φ pair hH X Y)
  let _ : Finite (chordInitialPoints (pair X Y) (L X) (L Y)) :=
    Finite.of_equiv _ (chordInitialEquiv (pair X Y) (hω).isNondegenerate)
  have hDisc : IsDiscrete (range (B X).embedding ∩ chordFlow (pair X Y) 0 1 ⁻¹' range (B Y).embedding) := by
    rw [hX, hY]
    exact (Set.toFinite (chordInitialPoints (pair X Y) (L X) (L Y))).isDiscrete
  let P := pair X Y
  let K₀ := range (B X).embedding
  let K₁ := range (B Y).embedding
  have hApply : ∀ {x y : HamiltonianChord (I := modelS) P K₀ K₁}
      (g h : HamiltonianChord (I := modelS) P K₀ K₁)
      (u : ℕ → Strip (I := modelS) P x y), (∀ n, (u n).energy ≤ A) →
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n), (u n).longitudinalWindowMass s 2 < ε) →
      Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (a n)) atTop
        (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))) →
      Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (b n)) atTop
        (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart))) →
      g = h ∧ Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1, stripDensity P (u n).map z)
        atTop (𝓝 0) := by
    intro x y g h u hu hm h₀ h₁
    exact hamiltonianStrip_neck_at_chord (pair X Y)
      (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E)) hω
      (roundGraphRelativePair_nativeNondegeneracy G φ pair hH X Y) hDisc g h u hu a b hab hm h₀ h₁
  rw [show K₀ = L X from hX, show K₁ = L Y from hY] at hApply
  exact hApply g h u hA hMass hstart hfinish

/-- On the actual moving cuts between consecutive graph profiles, the two
physical limiting Hamiltonian chords agree and the total original gap mass
tends to zero. The Darboux chart is chosen from the same selected pair. -/
theorem graphNativeStrip_adjacent_necks_match
    (pair : Label → Label → StripData (I := modelS) formS)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (X Y : Label) {input output : HamiltonianChord (I := modelS) (pair X Y) (L X) (L Y)}
    (u : ℕ → Strip (I := modelS) (pair X Y) input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, GraphNativeStripProfile (G := G) (X := X) (Y := Y) u (c i) χ)
    (σ : ℕ → ℕ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hOrder : ∀ i j, i < j → ∀ n, c i (σ n) + R n < c j (σ n) - R n)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ k, R n ≤ |s - c k (σ n)|) → (u (σ n)).longitudinalWindowMass s 2 < ε)
    (hLeft : ∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c i (σ n) - R n))
      atTop (𝓝 (ContinuousMap.const ChordInterval ((p i).output.val chordStart))))
    (hRight : ∀ i, Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).slice (c i (σ n) + R n))
      atTop (𝓝 (ContinuousMap.const ChordInterval ((p i).input.val chordStart))))
    (i j : Fin N) (hNext : j.val = i.val + 1) :
    (p i).input = (p j).output ∧
      Tendsto (fun n ↦ ∫ z in Icc (c i (σ n) + R n) (c j (σ n) - R n) ×ˢ Icc (0 : ℝ) 1,
        stripDensity (pair X Y) (u (σ n)).map z) atTop (𝓝 0) := by
  have hij : i < j := by
    change i.val < j.val
    rw [hNext]
    exact Nat.lt_succ_self _
  exact graphNativeStrip_neck_at_chord G φ pair hH X Y (p i).input (p j).output (u ∘ σ)
    (fun n ↦ hA (σ n)) (fun n ↦ c i (σ n) + R n) (fun n ↦ c j (σ n) - R n)
    (Eventually.of_forall (hOrder i j hij))
    (graphNativeStrip_local_mass_between_adjacent_cuts σ R hR hOrder hSmall i j hNext)
    (hRight i) (hLeft j)

end JainFirst.Floer.V4
