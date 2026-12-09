module

public import JainFirst.Pairwise.TrineHeightSelectedBubbleFree

/-!
# Actual finite first-height profile chains below twice pi

Every bounded sequence of nonstationary prescribed-height strips below
the actual disc threshold has a nonempty finite selected family without
concentration points. Its original endpoint chords match, its full energy
is retained and its signed relative class is eventually the profile sum.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

/-- Actual extraction and conservation below the trine disc threshold.
No profile family, endpoint matching, concentration exclusion, energy
identity or relative-class identity is an input. Every retained strip and
mass conclusion uses the original fixed datum and source subsequence. -/
theorem exists_prescribedHeight_lowEnergy_profile_chain
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
      (u : ℕ → Strip D input output) {A : ℝ},
      (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ),
        StrictMono σ ∧ ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, (p i).concentration = ∅) ∧ (∀ i, (p i).strip.Nonstationary) ∧
        (∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) ∧
        output = (p 0).output ∧
        (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
        (p (Fin.last N)).input = input ∧
        Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
        ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  obtain ⟨χ, hχ, hExtract⟩ :=
    exists_prescribedHeight_nonstationary_selected_strip_profiles ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hA hsmall hNonstationary
  obtain ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩ :=
    hExtract u hA hNonstationary
  let p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ :=
    fun i ↦ Classical.choice (hProfiles i)
  have hZ (i : Fin (N + 1)) : (p i).concentration = ∅ :=
    trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi hχ (p i)
      (fun n ↦ hA (σ n)) hsmall
  have hNon (i : Fin (N + 1)) : (p i).strip.Nonstationary :=
    trineSelectedStripProfile_nonstationary_of_concentration_empty (p i) (hZ i)
  obtain ⟨hOut, hMatch, hIn, hEnergy, hClass⟩ :=
    prescribedHeight_selected_finite_endpoints_energy_class ε D hH hε hπ
      (fun n ↦ hA (σ n)) p hOrder hSmall hZ
  exact ⟨N, σ, c, p, hσ, hBudget, hOrder, hOrdered, hZ, hNon, hSmall,
    hOut, hMatch, hIn, hEnergy, hClass⟩

end JainFirst.Pairwise.TrineAmbient
