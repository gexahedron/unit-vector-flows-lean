module

public import JainFirst.Pairwise.TrineHeightLowEnergyProfiles
public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Unbroken native convergence below twice the actual strip gap

For each fixed first-height datum, let κ be any supplied positive energy
gap of its actual nonstationary strips. The proof cannot shrink κ. A bounded nonstationary sequence with
energy below both 2π and 2κ has exactly one selected level. The original
compactified maps converge after actual longitudinal shifts, and the
unshifted original translation-quotient points converge to a native strip.
No index-additivity or compactness premise is supplied. This is a fixed
datum small-energy window, not a finiteness theorem for all isolated fibres.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Every supplied valid positive energy gap gives an unbroken subsequential limit in the
original native topologies below twice that gap and below the disc cost.
The limit has the original energy bound, and the original energies converge
to its energy on the same strict subsequence. -/
theorem prescribedHeight_smallEnergy_native_convergence_of_gap
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (κ : ℝ) (hκ : 0 < κ)
    (hGap : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → κ ≤ u.energy) :
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi → A < 2 * κ →
        ∀ hu : ∀ n, (u n).Nonstationary,
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
          StrictMono σ ∧ v.energy ≤ A ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) := by
  obtain ⟨χ, _, hExtract⟩ := exists_prescribedHeight_lowEnergy_profile_chain ε D hH hε hπ
  intro input output u A hA hDisc hTwice hu
  obtain ⟨N, σ, c, p, hσ, _, _, _, hZ, hNon, hSmall, _, _, _, hEnergy, _⟩ :=
    hExtract u hA hDisc hu
  have hSum : (∑ i, (p i).strip.energy) ≤ A :=
    le_of_tendsto hEnergy (Eventually.of_forall fun n ↦ hA (σ n))
  have hCost : ((N + 1 : ℕ) : ℝ) * κ ≤ ∑ i, (p i).strip.energy := by
    calc
      ((N + 1 : ℕ) : ℝ) * κ = ∑ _i : Fin (N + 1), κ := by simp
      _ ≤ ∑ i, (p i).strip.energy :=
        Finset.sum_le_sum fun i _ ↦ hGap (p i).input (p i).output (p i).strip (hNon i)
  have hN : N = 0 := by
    by_contra hn
    have hTwo : 2 ≤ N + 1 := by omega
    have hTwoReal : (2 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hTwo
    have hLower : 2 * κ ≤ A :=
      (mul_le_mul_of_nonneg_right hTwoReal hκ.le).trans (hCost.trans hSum)
    exact hLower.not_gt hTwice
  subst N
  have hSmallOne : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c 0 n| → ((u ∘ σ) n).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    refine ⟨R, hR, ?_⟩
    filter_upwards [hTail] with n hn s hs
    apply hn s
    intro i
    have hi : i = 0 := Fin.ext (by have hi := i.isLt; omega)
    simpa only [hi] using hs
  obtain ⟨τ, v, hv, hτ, hMap, hStrip, hQuotient⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_quotient ε D hH hε hπ
      (p 0) (fun n ↦ hA (σ n)) (fun n ↦ hu (σ n)) (hZ 0) hSmallOne
  have hEnergyEq : v.energy = (p 0).strip.energy := by
    simp only [Strip.energy, hMap]
  have hBound : v.energy ≤ A := by
    rw [hEnergyEq]
    simpa using hSum
  refine ⟨σ ∘ τ, (c 0) ∘ τ, v, hv, hσ.comp hτ, hBound,
    hStrip, hQuotient, ?_⟩
  have h := hEnergy.comp hτ.tendsto_atTop
  rw [hEnergyEq]
  simpa [Function.comp_def] using h

/-- Convenience form using the established fixed-datum gap. The stronger
preceding theorem applies to every supplied valid positive gap, so its
energy window cannot be shrunk by the convergence proof. -/
theorem exists_prescribedHeight_smallEnergy_native_convergence
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ),
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary → κ ≤ u.energy) ∧
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi → A < 2 * κ →
        ∀ hu : ∀ n, (u n).Nonstationary,
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
          StrictMono σ ∧ v.energy ≤ A ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) := by
  obtain ⟨κ, hκ, hGap⟩ := exists_prescribedHeight_nonstationary_energy_gap ε D hH hε hπ
  exact ⟨κ, hκ, hGap,
    prescribedHeight_smallEnergy_native_convergence_of_gap ε D hH hε hπ κ hκ hGap⟩

end JainFirst.Pairwise.TrineAmbient
