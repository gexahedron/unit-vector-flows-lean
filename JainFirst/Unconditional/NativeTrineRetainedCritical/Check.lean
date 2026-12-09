module

public import JainFirst.Unconditional.NativeTrineRetainedCritical.Main
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking
public import JainFirst.Pairwise.TrineHeightCriticalClassSource

/-!
# Independent expanded same-family critical consumer

The critical result is read at the literal original shifted source used by
physical first-disc witnesses and at the original stationary principal map.
The final dichotomy consumes the supplied selected family on either branch;
it calls no extractor and imposes none of the three extra compactness caps.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineRetainedCritical.Check

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeTrineIndexTwoBreaking

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)

/-- The expanded critical shape retains the original full endpoints,
subsequence, centre, profile map, energy, class and concentration set.
The source energy `2π` is derived, as required by the existing separate
critical-source-energy action. -/
theorem original_action_expanded
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hχ : 0 < χ) (hσ : StrictMono σ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    ∃ (j : Fin N) (P : TrineHeightCriticalBoundaryProfile u),
      N = 1 ∧ j.val = 0 ∧ P.cost = χ ∧ P.subsequence = σ ∧ P.shift = c j ∧
      HEq P.profile (p j) ∧
      P.principalStrip.map = (p j).strip.map ∧
      P.profile.strip.energy = (p j).strip.energy ∧
      P.profile.strip.polygonClass = (p j).strip.polygonClass ∧
      (∀ n, P.shiftedSource n = (u (σ n)).longitudinalShift (c j n)) ∧
      (∀ i, (p i).concentration = {P.point} ∧
        StationaryStrip (K.family.data K.parameter) (p i).strip ∧
        (p i).strip.energy = 0 ∧ K.localSystem.index (p i).strip = 0) ∧
      (P.point.im = 0 ∨ P.point.im = 1) ∧ input = output ∧
      (∀ n, (u n).energy = 2 * Real.pi) := by
  obtain ⟨j, P, hN, hj, hCost, hSub, hShift, hProfile, hMap, hEnergy, hClass,
      hShifted, hAll⟩ :=
    exists_same_profile_criticalBoundaryProfile K u hSourceIndex σ c p hχ hσ hOrder hSmall hConcentration
  exact ⟨j, P, hN, hj, hCost, hSub, hShift, hProfile,
    P.principalStrip_map.trans hMap, hEnergy, hClass, hShifted, hAll,
    P.boundary, P.source_ends, P.source_energy⟩

/-- Both branches classify the caller's selected profiles. This replaces
the old extra-cap consumers at the point where the full proof already has
its retained family; the original packet retains the relative law. -/
theorem retained_selected_profile_alternative
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hχ : 0 < χ) (hσ : StrictMono σ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) :
    Nonempty (SelectedBreaking K u σ c p) ∨
      ∃ (j : Fin N) (P : TrineHeightCriticalBoundaryProfile u),
        N = 1 ∧ P.cost = χ ∧ P.subsequence = σ ∧ P.shift = c j ∧ HEq P.profile (p j) := by
  classical
  by_cases hZ : ∀ i, (p i).concentration = ∅
  · exact Or.inl (exists_selectedBreaking K u hSourceIndex σ c p hσ hOrder hSmall hZ)
  have hConcentration : ∃ i, (p i).concentration.Nonempty := by
    obtain ⟨i, hi⟩ := not_forall.1 hZ
    exact ⟨i, Finset.nonempty_iff_ne_empty.2 hi⟩
  obtain ⟨j, P, hN, _hj, hCost, hSub, hShift, hProfile, _⟩ :=
    exists_same_profile_criticalBoundaryProfile K u hSourceIndex σ c p hχ hσ hOrder hSmall hConcentration
  exact Or.inr ⟨j, P, hN, hCost, hSub, hShift, hProfile⟩

end JainFirst.Unconditional.NativeTrineRetainedCritical.Check
