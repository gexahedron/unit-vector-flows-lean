module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
import all JainFirst.NativeInterface.V2.Strips

/-!
# Pair regularity of the selected pair data (Gate 2, v1.4)

`PairRegularityAcceptance` at the selected weight `δ⋆` for all sixteen ordered pairs of
`P⋆ = selectedPair G φ`:

* twelve pairs (both graph self pairs, the ten mixed pairs) are not height pairs and are regular
  by the relative family and the selected vertex choice
  (`selectedPair_regularityAcceptance_of_not_heightAt`, Spec/SelectedPair.lean);
* a height pair `(X, Y)` (the four torus pairs, a disjoint vertex/edge pair) carries
  `pair₀ X Y` (`J₀` at every time). Its pair regularity is reduced EXACTLY to the surjectivity
  input `HeightStripRegularity G φ X Y`: at EVERY nonstationary strip of `pair₀ X Y` (all indices,
  not only isolated strips) a spatial Fredholm chart (`SpatialChartAt`) whose linearization is
  onto (`heightPair_regularityAcceptance`). All other clauses (nondegeneracy, gaps and spectral
  realizations, chord decay at `δ⋆`, stationary regularity, realized quotient charts) are proved
  here from the uniform facts `HeightWeightFacts G φ δ⋆`. A chart with every property but
  surjectivity exists at every strip (`heightPair_spatialFredholmChart`).
* the disjoint pair has no chords, so its input is vacuous
  (`heightStripRegularity_of_disjoint`).

Hence `selectedPair_regularityAcceptance`: the torus input `TorusStripRegularity G φ` (Gate 7,
gate7b) gives pair regularity of every selected pair. This is an intermediate result: the
torus input is OPEN.

v1.4: `selectedPair_spatialSurjective`: from the torus input, an onto spatial chart at `δ⋆` at EVERY
nonstationary strip of EVERY selected pair (the relative pairs by
`selectedRelativePair_spatialSurjective`, the vertex self pair through `selectedVertexChoice_data`);
`spatialChartAt_of_eq` transports such charts along an equality of pair data.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ

/-- **The surjectivity input of a height pair** at the selected weight: at EVERY nonstationary
strip `u` of `pair₀ X Y` (every index, every component of the moduli space, not only isolated
strips) a spatial Fredholm chart centred at `u` whose linearization is onto. For the torus pairs
this is all-index regularity of the rank-one factor problems (lunes and their products)
transported to the actual weighted graph operator `S.spatialLinearization`. -/
@[expose] def HeightStripRegularity (X Y : Label) : Prop :=
  ∀ (input output : HamiltonianChord (pair₀ X Y) (L X) (L Y))
    (u : Strip (pair₀ X Y) input output), u.Nonstationary →
    SpatialChartAt G φ pair₀ X Y u (selectedWeight G φ) (fun _ D₀ ↦ Surjective D₀)

/-- At every strip of a height pair there is a spatial Fredholm chart at `δ⋆` (every clause of
the surjectivity input except surjectivity). -/
theorem heightPair_spatialFredholmChart (X Y : Label)
    (input output : HamiltonianChord (pair₀ X Y) (L X) (L Y))
    (u : Strip (pair₀ X Y) input output) :
    SpatialChartAt G φ pair₀ X Y u (selectedWeight G φ) (fun _ _ ↦ True) :=
  (selectedWeight_heightWeightFacts G φ).2.1 pair₀ (fun _ _ ↦ rfl)
    (roundGraphHeight_chordGraphNeighborhoods G φ) X Y input output u

/-- **Reduction of height-pair regularity to surjectivity.** -/
theorem heightPair_regularityAcceptance (X Y : Label) (hreg : HeightStripRegularity G φ X Y) :
    ∃ gap : HamiltonianChord (pair₀ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (pair₀ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4
        (selectedWeight G φ) (chordFlow (pair₀ X Y) 0) gap := by
  obtain ⟨hStat, _, hQuot, _, _, _, _, ⟨gap, hGap, hDecay⟩, -⟩ := selectedWeight_heightWeightFacts G φ
  have hH : ∀ X Y : Label, (pair₀ X Y).hamiltonian = (pair₀ X Y).hamiltonian := fun _ _ ↦ rfl
  have hRound := roundGraphHeight_chordGraphNeighborhoods G φ
  refine ⟨gap X Y, ?_, selectedWeight_pos G φ, graphBranes_valid G φ _, graphBranes_valid G φ _,
    NativeInterface.V2.graphBranes_support G φ _, NativeInterface.V2.graphBranes_support G φ _,
    roundGraphHeightPairData_nativeNondegenerate G φ X Y, hGap X Y, hDecay X Y, ?_, ?_⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · intro input output q
    refine Quotient.inductionOn q ?_
    rintro ⟨u, hu⟩
    exact hQuot pair₀ hH hRound X Y input output u hu (hreg input output u hu)
  · exact fun input output u hu ↦ hStat pair₀ hH hRound X Y input output u hu

/-- Pair regularity of a selected height pair from its surjectivity input. -/
theorem selectedPair_regularityAcceptance_of_heightAt {X Y : Label} (h : SelectedHeightAt G X Y)
    (hreg : HeightStripRegularity G φ X Y) :
    ∃ gap : HamiltonianChord (selectedPair G φ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4
        (selectedWeight G φ) (chordFlow (selectedPair G φ X Y) 0) gap := by
  rw [selectedPair_of_heightAt G φ h]
  exact heightPair_regularityAcceptance G φ X Y hreg

/-- The disjoint vertex/edge pair has no chords: its surjectivity input is vacuous. -/
theorem heightStripRegularity_of_disjoint
    (h : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    HeightStripRegularity G φ (some .vertex) (some .edge) := by
  have he := isEmpty_selectedPair_of_disjoint G φ h
  rw [selectedPair_of_disjoint G φ h] at he
  exact fun input _ _ _ ↦ (IsEmpty.false input).elim

/-- **The input Gate 7 (gate7b) supplies**: the surjectivity input on the four torus pairs. -/
@[expose] def TorusStripRegularity : Prop :=
  ∀ X Y : Label, V2.decoration X = .torus → V2.decoration Y = .torus →
    HeightStripRegularity G φ X Y

/-- **Pair regularity acceptance of all sixteen selected pairs**, at the selected weight, from
the torus input. Intermediate: `TorusStripRegularity G φ` is open (Gate 7). -/
theorem selectedPair_regularityAcceptance (hT : TorusStripRegularity G φ) (X Y : Label) :
    ∃ gap : HamiltonianChord (selectedPair G φ X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance (selectedPair G φ X Y) (L₀ := L X) (L₁ := L Y) hσ (B X) (B Y) 4
        (selectedWeight G φ) (chordFlow (selectedPair G φ X Y) 0) gap := by
  by_cases h : SelectedHeightAt G X Y
  · refine selectedPair_regularityAcceptance_of_heightAt G φ h ?_
    obtain ⟨hX, hY⟩ | ⟨hXv, hYe, hd⟩ := h
    · exact hT X Y hX hY
    · subst hXv hYe
      exact heightStripRegularity_of_disjoint G φ hd
  · exact selectedPair_regularityAcceptance_of_not_heightAt G φ h

/-- On the selected geometry: pair regularity of every pair datum of `D⋆ a`, from the torus input
(the seed parameter does not change pair data). -/
theorem selectedGeometry_pairRegularityAcceptance (hT : TorusStripRegularity G φ)
    (a : V5.Native.HamiltonianSeedParameters) (X Y : Label) :
    ∃ gap : HamiltonianChord ((selectedGeometry G φ a).pairData X Y) (L X) (L Y) → ℝ,
      PairRegularityAcceptance ((selectedGeometry G φ a).pairData X Y) (L₀ := L X) (L₁ := L Y) hσ
        (B X) (B Y) 4 (selectedWeight G φ) (chordFlow ((selectedGeometry G φ a).pairData X Y) 0)
        gap := by
  rw [selectedGeometry_pairData]
  exact selectedPair_regularityAcceptance G φ hT X Y

/-- Spatial charts at every nonstationary strip transport along an equality of the pair datum at
`(X, Y)` (`SpatialChartAt` depends on the family only through `pair X Y`). -/
theorem spatialChartAt_of_eq {pair pair' : Label → Label → StripData (I := sphereProductModel (Dart E))
      (sphereProductForm (Dart E))} {X Y : Label} {δ : ℝ}
    {Q : ∀ planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
      (StripW1p δ planes 4 →L[ℝ] StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4) → Prop}
    (h : pair X Y = pair' X Y)
    (h' : ∀ (input output : HamiltonianChord (pair' X Y) (L X) (L Y))
      (u : Strip (pair' X Y) input output), u.Nonstationary → SpatialChartAt G φ pair' X Y u δ Q)
    (input output : HamiltonianChord (pair X Y) (L X) (L Y))
    (u : Strip (pair X Y) input output) (hu : u.Nonstationary) :
    SpatialChartAt G φ pair X Y u δ Q := by
  have h'' : ∀ (input output : HamiltonianChord (pair' X Y) (L X) (L Y))
      (u : Strip (pair' X Y) input output), u.Nonstationary →
      SpatialChartAt G φ (fun _ _ ↦ pair' X Y) X Y u δ Q := h'
  change SpatialChartAt G φ (fun _ _ ↦ pair X Y) X Y u δ Q
  revert input output u hu
  rw [h]
  exact h''

/-- **Onto spatial charts at every nonstationary strip of every selected pair**, at `δ⋆`, from the
torus input (v1.4). Intermediate: `TorusStripRegularity G φ` is open (Gate 7). -/
theorem selectedPair_spatialSurjective (hT : TorusStripRegularity G φ) (X Y : Label)
    (input output : HamiltonianChord (selectedPair G φ X Y) (L X) (L Y))
    (u : Strip (selectedPair G φ X Y) input output) (hu : u.Nonstationary) :
    SpatialChartAt G φ (selectedPair G φ) X Y u (selectedWeight G φ) (fun _ D₀ ↦ Surjective D₀) := by
  by_cases hv : X = some .vertex ∧ Y = some .vertex
  · obtain ⟨rfl, rfl⟩ := hv
    exact spatialChartAt_of_eq G φ ((selectedPair_vertexSelf G φ).trans (selectedVertexChoice_data G φ))
      (selectedRelativePair_spatialSurjective G φ _ _) input output u hu
  by_cases h : SelectedHeightAt G X Y
  · refine spatialChartAt_of_eq G φ (pair' := pair₀) (selectedPair_of_heightAt G φ h) ?_ input output u hu
    obtain ⟨hX, hY⟩ | ⟨hXv, hYe, hd⟩ := h
    · exact hT X Y hX hY
    · subst hXv hYe
      exact heightStripRegularity_of_disjoint G φ hd
  · exact spatialChartAt_of_eq G φ (selectedPair_of_not_heightAt G φ h hv)
      (selectedRelativePair_spatialSurjective G φ X Y) input output u hu

end JainFirst.Unconditional.Polygon
