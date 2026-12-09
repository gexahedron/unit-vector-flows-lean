module

public import JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
public import JainFirst.Floer.SplitProductIsolatedFactors
import all JainFirst.StripCompactnessRescaling

/-!
# Selected profiles at the first disc threshold

At total energy at most `2π`, any retained concentration exhausts the
entire budget. Essentiality then forces a single selected profile. Its
strip is stationary and its concentration set consists of one boundary
point. This is a consequence of the actual profile budget; no bubble-tree
or energy conservation hypothesis is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- At the sharp disc threshold, the actual selected family is either
free of concentration or consists of one stationary profile carrying
exactly one boundary concentration point. -/
theorem trineSelectedStripProfiles_criticalEnergy_alternative
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {N : ℕ}
    {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile u (c i) χ)
    (hBudget : (∑ i, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ 2 * Real.pi) :
    (∀ i, (p i).concentration = ∅) ∨
      (N = 0 ∧ ∃ z : ℂ, (z.im = 0 ∨ z.im = 1) ∧
        (p 0).concentration = {z} ∧ (p 0).strip.energy = 0 ∧
        StationaryStrip D (p 0).strip) := by
  classical
  by_cases hZ : ∀ i, (p i).concentration = ∅
  · exact Or.inl hZ
  have hEnergyNonneg (i) : 0 ≤ (p i).strip.energy := (p i).strip.energy_nonneg
  have hAtomsNonneg (i) : 0 ≤ ∑ z ∈ (p i).concentration, trineConcentrationCost z :=
    Finset.sum_nonneg fun z _ ↦ (trineConcentrationCost_pos z).le
  have hPointCost (i) (z : ℂ) (hz : z ∈ (p i).concentration) :
      2 * Real.pi ≤ ∑ w ∈ (p i).concentration, trineConcentrationCost w :=
    (two_pi_le_trineConcentrationCost z).trans
      (Finset.single_le_sum (fun w _ ↦ (trineConcentrationCost_pos w).le) hz)
  have hSum : (∑ i, (p i).strip.energy) +
      (∑ i, ∑ z ∈ (p i).concentration, trineConcentrationCost z) ≤ 2 * Real.pi := by
    simpa only [Finset.sum_add_distrib] using hBudget
  have hAtomTotal : 2 * Real.pi ≤
      ∑ i, ∑ z ∈ (p i).concentration, trineConcentrationCost z := by
    obtain ⟨i, hi⟩ := not_forall.1 hZ
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hi
    exact (hPointCost i z hz).trans
      (Finset.single_le_sum (fun j _ ↦ hAtomsNonneg j) (Finset.mem_univ i))
  have hEnergySumZero : (∑ i, (p i).strip.energy) = 0 := by
    have hNonneg := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin (N + 1)))) ↦
      hEnergyNonneg i)
    linarith
  have hEnergyZero (i) : (p i).strip.energy = 0 := by
    apply le_antisymm _ (hEnergyNonneg i)
    exact (Finset.single_le_sum (fun j _ ↦ hEnergyNonneg j) (Finset.mem_univ i)).trans_eq
      hEnergySumZero
  have hNonempty (i) : (p i).concentration.Nonempty :=
    (p i).essential.resolve_right ((p i).strip.not_nonstationary_of_energy_eq_zero (hEnergyZero i))
  have hAllAtoms (i) :
      2 * Real.pi ≤ ∑ z ∈ (p i).concentration, trineConcentrationCost z := by
    obtain ⟨z, hz⟩ := hNonempty i
    exact hPointCost i z hz
  have hCount : (((N + 1 : ℕ) : ℝ) * (2 * Real.pi)) ≤ 2 * Real.pi := by
    calc
      _ = ∑ _i : Fin (N + 1), (2 * Real.pi) := by simp
      _ ≤ ∑ i, ∑ z ∈ (p i).concentration, trineConcentrationCost z :=
        Finset.sum_le_sum fun i _ ↦ hAllAtoms i
      _ ≤ 2 * Real.pi := by rw [hEnergySumZero, zero_add] at hSum; exact hSum
  have hLength : ((N + 1 : ℕ) : ℝ) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
    rw [mul_comm (2 * Real.pi) (((N + 1 : ℕ) : ℝ)), mul_one]
    exact hCount
  have hLengthNat : N + 1 ≤ 1 := by exact_mod_cast hLength
  have hN : N = 0 := by omega
  refine Or.inr ⟨hN, ?_⟩
  subst N
  have hAtomsBound : (∑ z ∈ (p 0).concentration, trineConcentrationCost z) ≤ 2 * Real.pi := by
    have hb := hBudget
    change (∑ i : Fin 1, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ 2 * Real.pi at hb
    simpa only [Fin.sum_univ_one, hEnergyZero, zero_add] using hb
  have hCard : ((p 0).concentration.card : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
    calc
      _ = ∑ _z ∈ (p 0).concentration, (2 * Real.pi) := by simp
      _ ≤ ∑ z ∈ (p 0).concentration, trineConcentrationCost z :=
        Finset.sum_le_sum fun z _ ↦ two_pi_le_trineConcentrationCost z
      _ ≤ 2 * Real.pi := hAtomsBound
  have hCardReal : ((p 0).concentration.card : ℝ) ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
    rw [mul_comm (2 * Real.pi) ((p 0).concentration.card : ℝ), mul_one]
    exact hCard
  have hCardNat : (p 0).concentration.card ≤ 1 := by exact_mod_cast hCardReal
  have hCardPos := Finset.card_pos.2 (hNonempty 0)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (p 0).concentration.card = 1 by omega)
  have hzMem : z ∈ (p 0).concentration := by rw [hz]; exact Finset.mem_singleton_self z
  have hCost : trineConcentrationCost z ≤ 2 * Real.pi :=
    (Finset.single_le_sum (fun w _ ↦ (trineConcentrationCost_pos w).le) hzMem).trans hAtomsBound
  have hNotInterior : z.im ∉ Ioo (0 : ℝ) 1 := by
    intro hi
    simp only [trineConcentrationCost, ite_eq_left hi] at hCost
    linarith [Real.pi_pos]
  have hBoundary : z.im = 0 ∨ z.im = 1 := by
    have hcc : z.im ∈ Icc (0 : ℝ) 1 := (p 0).concentration_subset hzMem
    rcases eq_or_lt_of_le hcc.1 with h | h
    · exact Or.inl h.symm
    rcases eq_or_lt_of_le hcc.2 with h' | h'
    · exact Or.inr h'
    exact (hNotInterior ⟨h, h'⟩).elim
  exact ⟨z, hBoundary, hz, hEnergyZero 0,
    (stationaryStrip_iff_not_nonstationary D _).2
      ((p 0).strip.not_nonstationary_of_energy_eq_zero (hEnergyZero 0))⟩

end JainFirst.Pairwise.TrineAmbient
