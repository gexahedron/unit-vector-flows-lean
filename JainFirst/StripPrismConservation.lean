module

public import JainFirst.StripCompactnessClass
public import JainFirst.StripCompactnessMonotonePeriods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian end cancellation in prism decompositions

Matching ordered chord ends cancel their Hamiltonian integrals. Combined with
an explicit labelled prism, the component energy/class identities imply exact
eventual class and energy conservation, and hence conservation in the limit.
The geometric prism and the energy/class identities are explicit hypotheses.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter HomologicalComplex TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.StripPrism

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- The Hamiltonian corrections of an ordered list of matching ends telescope. -/
theorem sum_end_corrections {n : ℕ} (h : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (h i.succ - h i.castSucc) = h (Fin.last n) - h 0 := by
  rw [Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ h
  have ht := Fin.sum_univ_castSucc h
  linarith

variable {ι κ : Type} {X : TopCat.{0}} {L : κ → Set X}

/-- Labelled prisms conserve classes and Hamiltonian energies when the displayed
component corrections match the two outer ends. There is no energy convergence premise. -/
theorem energy_conservation_of_hamiltonian_prisms [Fintype ι]
    (area : PolygonClass X L →+ ℝ) (inputIntegral outputIntegral : ℝ)
    {c : ℕ → (Cₛ X).X 2} {l : ℕ → (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    {energy : ℕ → ℝ} {componentEnergy correction : ι → ℝ}
    (henergy : ∀ n, energy n = area (PolygonClass.ofChains L (c n) (l n)) +
      inputIntegral - outputIntegral)
    (hcomponent : ∀ i, componentEnergy i = area (PolygonClass.ofChains L (a i) (b i)) +
      correction i)
    (hends : ∑ i, correction i = inputIntegral - outputIntegral)
    (hprism : ∀ᶠ n in atTop, ∃ W : (polygonComplex X L).X 3,
      inrX (labelledInclusion X L) 2 (c n) - inlX (labelledInclusion X L) 1 2 rfl (l n) -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    (∀ᶠ n in atTop, PolygonClass.ofChains L (c n) (l n) =
      ∑ i, PolygonClass.ofChains L (a i) (b i)) ∧
      (∀ᶠ n in atTop, energy n = ∑ i, componentEnergy i) ∧
        Tendsto energy atTop (𝓝 (∑ i, componentEnergy i)) := by
  have hclass : ∀ᶠ n in atTop, PolygonClass.ofChains L (c n) (l n) =
      ∑ i, PolygonClass.ofChains L (a i) (b i) := by
    filter_upwards [hprism] with n hn
    obtain ⟨W, hW⟩ := hn
    exact StripCompactness.class_eq_sum_of_prism W hW
  have heq : ∀ᶠ n in atTop, energy n = ∑ i, componentEnergy i := by
    filter_upwards [hclass] with n hn
    rw [henergy n, hn, map_sum]
    simp_rw [hcomponent]
    rw [Finset.sum_add_distrib, hends]
    ring
  exact ⟨hclass, heq, tendsto_const_nhds.congr' (heq.mono fun _ hn ↦ hn.symm)⟩

end JainFirst.StripPrism
