module

public import JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget
public import JainFirst.Pairwise.TrineHeightSelectedEndpoints
public import JainFirst.Pairwise.TrineHeightSelectedNonempty
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Actual finite trine chains with their retained concentration budget

Every bounded sequence of nonstationary prescribed-height strips produces
a nonempty finite chain of actual selected profiles. Its chords match and
its complete profile energies and all sharp local concentration costs share
one original energy bound. Concentration is retained at arbitrary energy.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- The sharp cost is twice pi per boundary point and four pi per interior
point. For concentration sets in the closed strip these exhaust the cases. -/
theorem sum_trineConcentrationCost_eq (Z : Finset ℂ) :
    (∑ z ∈ Z, trineConcentrationCost z) =
      ((Z.filter (fun z ↦ z.im ∉ Ioo (0 : ℝ) 1)).card : ℝ) * (2 * Real.pi) +
      ((Z.filter (fun z ↦ z.im ∈ Ioo (0 : ℝ) 1)).card : ℝ) * (4 * Real.pi) := by
  classical
  simp only [trineConcentrationCost, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Ordered escaping centers suffice for the sharp joint profile budget. -/
theorem trineSelectedStripProfiles_ordered_sum_energy_add_sum_cost_le
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {N : ℕ} {c : Fin N → ℕ → ℝ} {χ : ℝ}
    (hχ : 0 < χ) (p : ∀ i, TrineSelectedStripProfile u (c i) χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) :
    (∑ i, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ A := by
  apply trineSelectedStripProfiles_sum_energy_add_sum_cost_le hχ p hA
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have ht := tendsto_atTop_mono (fun n ↦ le_abs_self (c j n - c i n)) (hOrder i j h)
    simpa only [abs_sub_comm] using ht
  exact tendsto_atTop_mono (fun n ↦ le_abs_self (c i n - c j n)) (hOrder j i h)

/-- Bounded original nonstationary prescribed-height strips produce a
nonempty matched finite chain together with their complete profile energies
and the sharp costs of every actual retained concentration point. No
small-energy restriction, endpoint matching or energy accounting is an input. -/
theorem exists_prescribedHeight_profile_chain_with_concentration
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
      (u : ℕ → Strip D input output) {A : ℝ},
      (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ),
        StrictMono σ ∧ ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∑ i, ((p i).strip.energy +
          ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ A ∧
        (∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) ∧
        output = (p 0).output ∧
        (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
        (p (Fin.last N)).input = input := by
  obtain ⟨χ, hχ, hExtract⟩ :=
    exists_prescribedHeight_nonstationary_selected_strip_profiles ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hA hNonstationary
  obtain ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩ :=
    hExtract u hA hNonstationary
  let p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ :=
    fun i ↦ Classical.choice (hProfiles i)
  have hSharp := trineSelectedStripProfiles_ordered_sum_energy_add_sum_cost_le hχ p
    (fun n ↦ hA (σ n)) hOrder
  obtain ⟨hOut, hMatch, hIn⟩ := prescribedHeight_selected_finite_endpoints ε D hH hε hπ
    (fun n ↦ hA (σ n)) p hOrder hSmall
  exact ⟨N, σ, c, p, hσ, hBudget, hOrder, hOrdered, hSharp, hSmall, hOut, hMatch, hIn⟩

end JainFirst.Pairwise.TrineAmbient
