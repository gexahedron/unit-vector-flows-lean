module

public import JainFirst.Pairwise.NativeSelectedStageChainConcentration
public import JainFirst.Pairwise.NativeSelectedStageConcentrationProfiles
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate

/-!
# The original selected chain and its geometric concentration obstruction

The same retained ordinary family and original stage weight construct one
source subsequence, one matched ordered chain and its actual closed class.
Its physical energy deficit is pi times that class's genuine determinant
Maslov integer, and the same integer pays two units for every retained
boundary concentration and four for every interior concentration.  The
physical cutoff is the energy of `u 0`, obtained for every source from the
already proved same-ended original Fredholm-index comparison.

No cross-ended Fredholm-index additivity or energy conservation is asserted.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageChain

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients NativeStageConcentration
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Xₛ" => TopCat.of (Dart E → UnitSphere)

attribute [local instance] JainFirst.Pairwise.nativeSelectedStageEnergyBoundExponentInst

/-- The retained-index source sequence constructs one nonempty matched
chain, its actual closed class, exact source-energy deficit, and sharp
integer concentration budget.  No mass, class or index-additivity premise
is supplied.  The same `P`, original weight and profiles occur throughout. -/
theorem ordinaryStage_fixedIndex_profiles_with_closedMaslov_budget
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (k : ℤ) :
    ∃ χ > (0 : ℝ), ∃ B : ℝ, 0 ≤ B ∧
      ∀ (s : Finset E) (hs : s ≠ ∅)
        (input output : mixedStageChord G (P.data s) s)
        (u : ℕ → Strip (P.data s) input output),
        (∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = k) →
        (∀ n, (u n).Nonstationary) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
          (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
          (q : (PolygonClass.boundary (X := Xₛ) (mixedStageLabels G)).ker),
          ((N + 1 : ℕ) : ℝ) * χ ≤ B ∧
          NativeSelectedProfilesAlong G χ u σ c p ∧
          (u 0).energy ≤ B ∧
          output = (p 0).output ∧
          (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
          (p (Fin.last N)).input = input ∧
          q.val = mixedStagePairClassMap G s ((u 0).polygonClass - ∑ i, (p i).strip.polygonClass) ∧
          (u 0).energy - ∑ i, (p i).strip.energy =
            Real.pi * (mixedStageClosedDeterminantMaslov G φ q : ℝ) ∧
          (∑ i, (2 * ((p i).concentration.filter (fun z ↦ z.im ∉ Ioo (0 : ℝ) 1)).card +
            4 * ((p i).concentration.filter (fun z ↦ z.im ∈ Ioo (0 : ℝ) 1)).card : ℤ)) ≤
              mixedStageClosedDeterminantMaslov G φ q := by
  obtain ⟨χ, hχ, B, hB, hExtract⟩ :=
    ordinaryStage_fixedIndex_matched_profiles_with_budget G φ P hw k
  refine ⟨χ, hχ, B, hB, ?_⟩
  intro s hs input output u hk hu
  obtain ⟨N, σ, c, p, hBudget, hLevels, hSharp, hSource, hOut, hMatch, hIn⟩ :=
    hExtract s hs input output u hk hu
  let q := stageClosedDifference G (u 0) (fun i ↦ (p i).input) (fun i ↦ (p i).output)
    (fun i ↦ (p i).strip) hOut hMatch hIn
  have hnd := stageNondegenerate G φ axes F aL P s
  have hEnergy := energy_sub_eq_pi_mul_closedMaslov G φ (u 0)
    (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    hOut hMatch hIn hnd
  rw [Finset.sum_add_distrib] at hSharp
  have hMass := mass_deficit_le_pi_mul_closedMaslov G φ (u 0)
    (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    hOut hMatch hIn hnd (∑ i, ∑ z ∈ (p i).concentration, cost z) hSharp
  rw [sum_cost_eq_pi_mul_charge] at hMass
  have hCharge := (mul_le_mul_iff_right₀ Real.pi_pos).mp hMass
  refine ⟨N, σ, c, p, q, hBudget, hLevels, hSource, hOut, hMatch, hIn, rfl, hEnergy, ?_⟩
  exact_mod_cast hCharge

end JainFirst.Pairwise.NativeSelectedStageChain
