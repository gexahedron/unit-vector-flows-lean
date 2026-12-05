module

public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
public import JainFirst.Pairwise.NativeSelectedStageConcentrationBudget

/-!
# Actual concentration bounds from the source-minus-chain Maslov class

For the original actual source, ordered profiles and full matching chord
ends, the concentration mass is bounded by the genuine closed Maslov
integer of the source minus the selected chain.  The energy cutoff in this
argument is the energy of that original source, not a coarser prescribed
bound.  All physical concentration estimates are constructed.

The result gives the precise remaining obstruction to the low-index
compactness conclusion.  It does not identify this closed Maslov integer
with the source Fredholm index minus the sum of profile Fredholm indices.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageChain

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients NativeStageConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Exact integer normalization of all actual concentration charges. -/
theorem sum_cost_eq_pi_mul_charge {ι : Type*} [Fintype ι] (Z : ι → Finset ℂ) :
    (∑ i, ∑ z ∈ Z i, cost z) = Real.pi *
      ((∑ i, (2 * ((Z i).filter (fun z ↦ z.im ∉ Ioo (0 : ℝ) 1)).card +
        4 * ((Z i).filter (fun z ↦ z.im ∈ Ioo (0 : ℝ) 1)).card : ℤ) : ℤ) : ℝ) := by
  classical
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_cost_eq]
  ring

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "Xₛ" => TopCat.of (Dart E → UnitSphere)

/-- A selected matched chain pays two genuine Maslov units per boundary
concentration and four per interior concentration.  Its physical source
budget and concentration estimates are proved from the original maps. -/
theorem selectedProfiles_charge_le_closedMaslov
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input output : mixedStageChord G A s} (source : Strip A input output)
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      A (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow A 0))
    {w : ℕ → Strip A input output} {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (hχ : 0 < χ) (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hA : ∀ n, (w n).energy ≤ source.energy)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOut : output = (p 0).output)
    (hMatch : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output)
    (hIn : (p (Fin.last N)).input = input) :
    (∑ i, (2 * ((p i).concentration.filter (fun z ↦ z.im ∉ Ioo (0 : ℝ) 1)).card +
      4 * ((p i).concentration.filter (fun z ↦ z.im ∈ Ioo (0 : ℝ) 1)).card : ℤ)) ≤
      mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source (fun i ↦ (p i).input) (fun i ↦ (p i).output)
          (fun i ↦ (p i).strip) hOut hMatch hIn) := by
  have hSharp := selectedProfiles_ordered_sum_energy_add_sum_cost_le φ hχ p hA hOrder
  rw [Finset.sum_add_distrib] at hSharp
  have h := mass_deficit_le_pi_mul_closedMaslov G φ source
    (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    hOut hMatch hIn hnd (∑ i, ∑ z ∈ (p i).concentration, cost z) hSharp
  rw [sum_cost_eq_pi_mul_charge] at h
  have hi := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
  exact_mod_cast hi

/-- A geometric closed Maslov deficit strictly below two excludes every
retained concentration point; actual profile essentiality then makes all
the same levels nonstationary.  This hypothesis is the closed-class
Maslov integer, and is not the Fredholm index of the source strip. -/
theorem selectedProfiles_no_concentration_of_closedMaslov_lt_two
    {A : StripData (sphereProductForm (Dart E))} {s : Finset E}
    {input output : mixedStageChord G A s} (source : Strip A input output)
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel s)
      A (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam s) (chordFlow A 0))
    {w : ℕ → Strip A input output} {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (hχ : 0 < χ) (p : ∀ i, ActualStageSelectedProfile G w (c i) χ)
    (hA : ∀ n, (w n).energy ≤ source.energy)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hOut : output = (p 0).output)
    (hMatch : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output)
    (hIn : (p (Fin.last N)).input = input)
    (hMaslov : mixedStageClosedDeterminantMaslov G φ
      (stageClosedDifference G source (fun i ↦ (p i).input) (fun i ↦ (p i).output)
        (fun i ↦ (p i).strip) hOut hMatch hIn) < 2) :
    ∀ i, (p i).concentration = ∅ ∧ (p i).strip.Nonstationary := by
  classical
  have hCharge := selectedProfiles_charge_le_closedMaslov G φ source hnd hχ p
    hA hOrder hOut hMatch hIn
  have hCost := mul_lt_mul_of_pos_left
    (Int.cast_lt.mpr (lt_of_le_of_lt hCharge hMaslov)) Real.pi_pos
  rw [← sum_cost_eq_pi_mul_charge] at hCost
  norm_num only [Int.cast_ofNat] at hCost
  intro i
  have hZ : (p i).concentration = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    have hPoint : cost z ≤ ∑ z ∈ (p i).concentration, cost z :=
      Finset.single_le_sum (fun w _ ↦ (cost_pos w).le) hz
    have hLevel : (∑ z ∈ (p i).concentration, cost z) ≤
        ∑ j, ∑ z ∈ (p j).concentration, cost z :=
      Finset.single_le_sum
        (f := fun j ↦ ∑ z ∈ (p j).concentration, cost z)
        (fun j _ ↦ Finset.sum_nonneg fun w _ ↦ (cost_pos w).le) (Finset.mem_univ i)
    have hCostLower := (two_pi_le_cost z).trans (hPoint.trans hLevel)
    nlinarith
  refine ⟨hZ, ?_⟩
  rcases (p i).essential with h | h
  · rw [hZ] at h
    exact (Finset.not_nonempty_empty h).elim
  · exact h

end JainFirst.Pairwise.NativeSelectedStageChain
