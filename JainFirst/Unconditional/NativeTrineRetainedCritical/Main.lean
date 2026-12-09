module

public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness

/-!
# The critical shape of the original retained local-S profiles

The supplied selected family is retained literally. The original packet's
local index system and relative energy law imply that any concentration
forces source energy `2π`, stationary profiles and a single boundary atom.
No additional weight cap, local datum or profile extraction is used.

This contribution depends on the separately owned index-two breaking action
only for its minimal original-packet interface and the shared source-energy
and certified-index equality helpers. It does not duplicate that action.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineRetainedCritical

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeTrineIndexTwoBreaking

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)

/-- The source index, sharp original budget and positivity in the retained
system determine the critical shape of these very profiles. -/
private theorem critical_shape_of_concentration
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hχ : 0 < χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    N = 0 ∧ ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧
      (p 0).concentration = {z} ∧ (p 0).strip.energy = 0 ∧
      StationaryStrip (K.family.data K.parameter) (p 0).strip ∧
      (∀ n, (u n).energy = 2 * Real.pi) := by
  classical
  obtain ⟨hSame, _hNonstationary⟩ :=
    source_energy_and_nonstationarity K u hSourceIndex
  have hSharp := trineSelectedStripProfiles_ordered_sum_energy_add_sum_cost_le
    hχ p (fun n ↦ (hSame (σ n)).le) hOrder
  obtain ⟨hOut, hMatch, hIn⟩ := prescribedHeight_selected_finite_endpoints
    ε (K.family.data K.parameter) (K.family.height K.parameter) hε hπ
    (fun n ↦ (hSame (σ n)).le) p hOrder hSmall
  obtain ⟨T₀, hCert₀, hIndex₀⟩ := hSourceIndex 0
  have hDefect := K.relative input output (u 0) T₀ 2 hCert₀ hIndex₀
    N (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    (fun i ↦ K.localSystem.transport (p i).strip)
    (fun i ↦ K.localSystem.index (p i).strip)
    (fun i ↦ K.localSystem.certified (p i).strip)
    (fun i ↦ K.localSystem.hasIndex (p i).strip) hOut hMatch hIn
  have hAtomsNonneg (i) : 0 ≤ ∑ z ∈ (p i).concentration, trineConcentrationCost z :=
    Finset.sum_nonneg fun z _ ↦ (trineConcentrationCost_pos z).le
  have hAtomTotal : 2 * Real.pi ≤
      ∑ i, ∑ z ∈ (p i).concentration, trineConcentrationCost z := by
    obtain ⟨i, z, hz⟩ := hConcentration
    exact (two_pi_le_trineConcentrationCost z).trans
      ((Finset.single_le_sum (fun w _ ↦ (trineConcentrationCost_pos w).le) hz).trans
        (Finset.single_le_sum (fun j _ ↦ hAtomsNonneg j) (Finset.mem_univ i)))
  have hDefectLower : 2 * Real.pi ≤ (u 0).energy - ∑ i, (p i).strip.energy := by
    have h := hSharp
    rw [Finset.sum_add_distrib] at h
    linarith
  have hSumNonneg : (0 : ℤ) ≤ ∑ i, K.localSystem.index (p i).strip :=
    Finset.sum_nonneg fun i _ ↦ K.localSystem.index_nonneg (p i).strip
  have hScaledNonpos : Real.pi * ((∑ i, K.localSystem.index (p i).strip : ℤ) : ℝ) ≤ 0 := by
    have h := hDefect
    rw [Int.cast_sub, Int.cast_ofNat] at h
    nlinarith only [h, hDefectLower]
  have hSumZero : (∑ i, K.localSystem.index (p i).strip : ℤ) = 0 := by
    have hScaledZero := le_antisymm hScaledNonpos
      (mul_nonneg Real.pi_pos.le (Int.cast_nonneg hSumNonneg))
    have hReal := (mul_eq_zero.mp hScaledZero).resolve_left Real.pi_ne_zero
    exact_mod_cast hReal
  have hEachZero (i) : K.localSystem.index (p i).strip = 0 := by
    apply le_antisymm _ (K.localSystem.index_nonneg (p i).strip)
    exact (Finset.single_le_sum (fun j _ ↦ K.localSystem.index_nonneg (p j).strip)
      (Finset.mem_univ i)).trans_eq hSumZero
  have hStationary (i) : ¬(p i).strip.Nonstationary := by
    intro hi
    have h := K.localSystem.index_pos (p i).strip hi
    rw [hEachZero i] at h
    omega
  have hEnergyZero (i) : (p i).strip.energy = 0 :=
    trineStrip_energy_eq_zero_of_not_nonstationary (p i).strip (hStationary i)
  have hEnergySumZero : (∑ i, (p i).strip.energy) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hEnergyZero i
  have hCriticalEnergy : (u 0).energy = 2 * Real.pi := by
    simpa only [hEnergySumZero, sub_zero, hSumZero, Int.cast_ofNat, mul_comm] using hDefect
  have hCriticalBudget : (∑ i, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ 2 * Real.pi := by
    simpa only [hCriticalEnergy] using hSharp
  rcases trineSelectedStripProfiles_criticalEnergy_alternative p hCriticalBudget with hEmpty | hAtom
  · obtain ⟨i, z, hz⟩ := hConcentration
    simp only [hEmpty i, Finset.notMem_empty] at hz
  obtain ⟨hN, z, hBoundary, hConcentrationEq, hEZero, hStat⟩ := hAtom
  exact ⟨hN, z, hBoundary, hConcentrationEq, hEZero, hStat,
    fun n ↦ (hSame n).trans hCriticalEnergy⟩

/-- Assemble the critical boundary profile from the supplied original
selected family. The dependent profile itself, subsequence and centres are
retained. A possibly empty family is allowed in the interface and is
excluded by the actual concentration premise. -/
theorem exists_same_profile_criticalBoundaryProfile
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
      P.profile.strip.map = (p j).strip.map ∧
      P.profile.strip.energy = (p j).strip.energy ∧
      P.profile.strip.polygonClass = (p j).strip.polygonClass ∧
      (∀ n, (u (P.subsequence n)).longitudinalShift (P.shift n) =
        (u (σ n)).longitudinalShift (c j n)) ∧
      (∀ i, (p i).concentration = {P.point} ∧
        StationaryStrip (K.family.data K.parameter) (p i).strip ∧
        (p i).strip.energy = 0 ∧ K.localSystem.index (p i).strip = 0) := by
  classical
  cases N with
  | zero =>
    obtain ⟨i, _⟩ := hConcentration
    exact i.elim0
  | succ N =>
    obtain ⟨hN, z, hBoundary, hConcentrationEq, hEZero, hStat, hEnergy⟩ :=
      critical_shape_of_concentration K u hSourceIndex σ c p hχ hOrder hSmall hConcentration
    subst N
    obtain ⟨hSame, _⟩ := source_energy_and_nonstationarity K u hSourceIndex
    obtain ⟨hOut, _hMatch, hIn⟩ := prescribedHeight_selected_finite_endpoints
      ε (K.family.data K.parameter) (K.family.height K.parameter) hε hπ
      (fun n ↦ (hSame (σ n)).le) p hOrder hSmall
    change (p 0).input = input at hIn
    have hEnds : input = output := by
      have h := stationaryStrip_endpoints (K.family.data K.parameter) (p 0).strip hStat
      rw [hIn, ← hOut] at h
      exact h.symm
    have hSmall₀ : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        radius ≤ |s - c 0 n| → (u (σ n)).longitudinalWindowMass s 2 < η := by
      intro η hη
      obtain ⟨radius, hradius, hsmall⟩ := hSmall η hη
      refine ⟨radius, hradius, hsmall.mono fun n hn s hs ↦ hn s ?_⟩
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      simpa only [hi] using hs
    let P : TrineHeightCriticalBoundaryProfile u :=
      ⟨χ, hχ, σ, hσ, c 0, p 0, z, hBoundary, hConcentrationEq,
        hIn, hOut.symm, hEZero, hStat, hEnds, hEnergy, hSmall₀⟩
    refine ⟨0, P, rfl, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, rfl,
      (fun _ ↦ rfl), ?_⟩
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    exact ⟨hConcentrationEq, hStat, hEZero,
      K.localSystem.index_zero (p 0).strip
        ((stationaryStrip_iff_not_nonstationary (K.family.data K.parameter) _).1 hStat)⟩

/-- The narrow concentration-shape action for the same supplied family.
This only reads the one retained constructor; it selects no new profile. -/
theorem selected_concentration_shape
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
    N = 1 ∧ ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧
      ∀ i, (p i).concentration = {z} ∧
        StationaryStrip (K.family.data K.parameter) (p i).strip := by
  obtain ⟨_j, P, hN, _hj, _hCost, _hSub, _hShift, _hProfile, _hMap, _hEnergy,
      _hClass, _hShifted, hAll⟩ :=
    exists_same_profile_criticalBoundaryProfile K u hSourceIndex σ c p hχ hσ hOrder hSmall hConcentration
  exact ⟨hN, P.point, P.boundary, fun i ↦ ⟨(hAll i).1, (hAll i).2.1⟩⟩

/-- The separate original-source energy action reads the same retained
critical constructor. No energy bound or target energy is a premise. -/
theorem selected_concentration_source_energy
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
    ∀ n, (u n).energy = 2 * Real.pi := by
  obtain ⟨_j, P, _⟩ :=
    exists_same_profile_criticalBoundaryProfile K u hSourceIndex σ c p hχ hσ hOrder hSmall hConcentration
  exact P.source_energy

end JainFirst.Unconditional.NativeTrineRetainedCritical
