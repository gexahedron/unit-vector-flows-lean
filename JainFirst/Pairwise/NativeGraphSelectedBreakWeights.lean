module

public import JainFirst.Floer.NativeStripSelectedConservation
public import JainFirst.NativeStripAnalyticEnergyGap
public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Pairwise.NativeGraphBreakRetracts
public import JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Pairwise.NativeGraphStrips

/-!
# Actual selected graph-stage two-level ends retain their weights

The literal intermediate stages and a single selected height Hamiltonian
admit a finite ordered extraction of genuine original-energy profiles.
For a bubble-free two-profile branch of this extraction, the full selected
sequence has exact limiting energy and eventually the product of the two
native unit monomials. No class, energy identity or gluing comparison is
supplied to the weighted conclusion.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "inclS" => sphereProductInclusion D
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s

omit [Fintype V] [DecidableEq E] in
private theorem actualStage_chordInitial_discrete {P : StripData formS} {s : Finset E}
    (hFinite : Finite (HamiltonianChord P G.vertexConstraint (edgeStage s))) :
    IsDiscrete (chordInitialPoints P G.vertexConstraint (edgeStage s)) := by
  let := hFinite
  let : Finite (chordInitialPoints P G.vertexConstraint (edgeStage s)) :=
    Finite.of_equiv (HamiltonianChord P G.vertexConstraint (edgeStage s)) (chordInitialEquiv P (sympS).isNondegenerate)
  exact (Set.toFinite _).isDiscrete

/-- The selected original-energy extracted profile of a literal intermediate
stage. It uses precisely the compactified strip map and product sphere metric
that the common coefficient reader evaluates. -/
abbrev ActualStageSelectedProfile {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    (w : ℕ → Strip P input output) (c : ℕ → ℝ) (χ : ℝ) :=
  NativeSelectedStripProfile sympS inclS w c χ

/-- A fixed actual nondegenerate graph-stage datum has a uniform positive
profile cost, actual finite selected profiles, and a vanishing local-mass
remainder away from all selected centers. The graph geometry supplies the
positive nonstationary energy gap rather than assuming it. -/
theorem exists_actualStage_selected_strip_profiles (P : StripData formS) (s : Finset E)
    (hnd : NondegeneratePair (I₀ := (B).model) (I₁ := (C s).model)
      P (sympS).isNondegenerate (B).embedding (C s).embedding (chordFlow P 0))
    (hFinite : Finite (HamiltonianChord P G.vertexConstraint (edgeStage s))) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
      (w : ℕ → Strip P input output) {A : ℝ}, (∀ n, (w n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (ActualStageSelectedProfile G (w ∘ σ) (c i) χ)) ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
          (∀ i, R ≤ |r - c i n|) → (w (σ n)).longitudinalWindowMass r 2 < ε := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  have hL₀ : range (B).embedding = G.vertexConstraint := range_vertexBraneParam G φ
  have hL₁ : range (C s).embedding = edgeStage s := range_nativeStageParam s
  have hFinite' : Finite (HamiltonianChord P (range (B).embedding) (range (C s).embedding)) := by
    rwa [hL₀, hL₁]
  have hgap := exists_hamiltonianStrip_analytic_energyGap P (sphereProductInclusion_isometry D)
    (sphereProductInclusion_isImmersion D) sympS hnd hFinite'
  rw [hL₀, hL₁] at hgap
  obtain ⟨η, hη, hgap⟩ := hgap
  exact exists_nativeStrip_selected_profiles sympS (sphereProductInclusion_isometry D)
    (sphereProductInclusion_isImmersion D) hnd.1 hnd.2.1 hL₀.symm hL₁.symm
    (actualStage_chordInitial_discrete G hFinite) hη (fun w hw ↦ hgap _ _ w hw)

/-- A single actual height choice constructs the extraction for every
intermediate graph stage, without changing its compatible structure. -/
theorem exists_simultaneous_actualStage_selected_strip_profiles (reference : StripData formS) :
    ∃ a : D → Vec3, let P := sphereHeightStripData reference a
      (∀ s : Finset E, NondegeneratePair (I₀ := (B).model) (I₁ := (C s).model)
        P (sympS).isNondegenerate (B).embedding (C s).embedding (chordFlow P 0)) ∧
      (∀ s : Finset E, Finite (HamiltonianChord P G.vertexConstraint (edgeStage s))) ∧
      ∀ s : Finset E, ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
        (w : ℕ → Strip P input output) {A : ℝ}, (∀ n, (w n).energy ≤ A) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
          (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
          (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
          (∀ i, Nonempty (ActualStageSelectedProfile G (w ∘ σ) (c i) χ)) ∧
          ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
            (∀ i, R ≤ |r - c i n|) → (w (σ n)).longitudinalWindowMass r 2 < ε := by
  obtain ⟨a, hnd, hFinite⟩ := exists_mixedStage_nondegenerate_finite_chords G φ reference
  exact ⟨a, hnd, hFinite,
    fun s ↦ exists_actualStage_selected_strip_profiles G φ _ s (hnd s) (hFinite s)⟩

/-- At every bubble-free two-profile branch of the genuine selected
extraction, no energy is lost and the localized coefficient product is
valid on the full selected sequence. The ambient embedding, both supports,
chord discreteness and retractions are all those of this literal stage. -/
theorem actualStage_selected_two_level_energy_and_unitMonomial
    {P : StripData formS} {s : Finset E}
    (hnd : NondegeneratePair (I₀ := (B).model) (I₁ := (C s).model)
      P (sympS).isNondegenerate (B).embedding (C s).embedding (chordFlow P 0))
    (hFinite : Finite (HamiltonianChord P G.vertexConstraint (edgeStage s)))
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {w : ℕ → Strip P input output} {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    {c : Fin 2 → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      (∀ i, R ≤ |r - c i n|) → (w n).longitudinalWindowMass r 2 < ε)
    (hZ : ∀ i, (p i).concentration = ∅) :
    Tendsto (fun n ↦ (w n).energy) atTop (𝓝 ((p 0).strip.energy + (p 1).strip.energy)) ∧
      ∀ {K : Type} [CommMonoid K] (f : E → Kˣ), ∀ᶠ n in atTop,
        (∏ e, f e ^ stageStripExponent G φ (w n) e) =
          (∏ e, f e ^ stageStripExponent G φ (p 0).strip e) *
            (∏ e, f e ^ stageStripExponent G φ (p 1).strip e) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  obtain ⟨retracts⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  obtain ⟨hE, hClass⟩ := nativeStrip_selected_two_level_class_energy (sphereProductInclusion_isometry D)
    (sphereProductInclusion_isImmersion D) sympS hnd (range_vertexBraneParam G φ).symm
    (range_nativeStageParam s).symm (actualStage_chordInitial_discrete G hFinite) retracts
    hA p hOrder hSmall hZ
  refine ⟨hE, fun {K} _ f ↦ ?_⟩
  filter_upwards [hClass] with n hn
  unfold stageStripExponent
  rw [hn, map_add]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.GraphCoefficients
