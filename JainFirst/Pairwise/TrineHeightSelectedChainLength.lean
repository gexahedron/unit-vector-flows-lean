module

public import JainFirst.Pairwise.TrineHeightLowEnergyProfiles
public import JainFirst.Pairwise.TrineHeightChainLength
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# At most three actual selected levels below the disc threshold

The ordered profiles extracted from an actual bounded nonstationary
sequence give a chain of original Hamiltonian chords. Full energy
conservation puts its total energy below `2π`; the closed-chain energy
period then rules out every repeated chord. There are four actual chords,
so at most three levels occur. No regularity or index-additivity condition
is used, and all original profile and conservation conclusions are kept.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- Actual extraction below the disc threshold has one, two, or three
nonstationary levels. The original chords along the extracted chain are
pairwise distinct, including the two external chords. Neither a profile
family nor a chain, compactness, regularity, or index identity is assumed. -/
theorem exists_prescribedHeight_lowEnergy_profile_chain_length_le_three
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
      (u : ℕ → Strip D input output) {A : ℝ},
      (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
        (chords : Fin (N + 1 + 1) → HamiltonianChord D globalTrine globalEquators),
        N ≤ 2 ∧ Injective chords ∧ chords 0 = output ∧ chords (Fin.last (N + 1)) = input ∧
        (∀ i, chords i.succ = (p i).input ∧ chords i.castSucc = (p i).output) ∧
        StrictMono σ ∧ ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, (p i).concentration = ∅) ∧ (∀ i, (p i).strip.Nonstationary) ∧
        (∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) ∧
        output = (p 0).output ∧
        (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
        (p (Fin.last N)).input = input ∧
        Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
        ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  classical
  obtain ⟨χ, hχ, hExtract⟩ := exists_prescribedHeight_lowEnergy_profile_chain ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hBound hDisc hu
  obtain ⟨N, σ, c, p, hσ, hBudget, hOrder, hOrdered, hZ, hNon,
      hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩ := hExtract u hBound hDisc hu
  let chords : Fin (N + 1 + 1) → HamiltonianChord D globalTrine globalEquators :=
    Fin.cases (p 0).output (fun i ↦ (p i).input)
  have hInput (i : Fin (N + 1)) : chords i.succ = (p i).input := rfl
  have hOutput (i : Fin (N + 1)) : chords i.castSucc = (p i).output := by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact hMatch j
  have hRetarget (i : Fin (N + 1)) :
      ∃ v : Strip D (chords i.succ) (chords i.castSucc),
        v.map = (p i).strip.map ∧ v.energy = (p i).strip.energy ∧ v.Nonstationary := by
    rw [hInput i, hOutput i]
    exact ⟨(p i).strip, rfl, rfl, hNon i⟩
  choose v _ hRetargetEnergy hRetargetNon using hRetarget
  have hSumBound : (∑ i, (p i).strip.energy) ≤ A :=
    le_of_tendsto hEnergy (Eventually.of_forall fun n ↦ hBound (σ n))
  have hChainEnergy : (∑ i, (v i).energy) < 2 * Real.pi := by
    simp_rw [hRetargetEnergy]
    exact hSumBound.trans_lt hDisc
  have hInjective := prescribedHeight_stripChain_chords_injective_of_energy_lt_two_pi
    ε D hH hε hπ chords v hRetargetNon hChainEnergy
  have hLength := prescribedHeight_stripChain_length_le_three_of_energy_lt_two_pi
    ε D hH hε hπ chords v hRetargetNon hChainEnergy
  have hN : N ≤ 2 := by omega
  have hFirst : chords 0 = output := hOut.symm
  have hLast : chords (Fin.last (N + 1)) = input :=
    (hInput (Fin.last N)).trans hIn
  exact ⟨N, σ, c, p, chords, hN, hInjective, hFirst, hLast,
    fun i ↦ ⟨hInput i, hOutput i⟩, hσ, hBudget, hOrder, hOrdered, hZ, hNon,
    hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩

end JainFirst.Pairwise.TrineAmbient
