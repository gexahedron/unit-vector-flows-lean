module

public import JainFirst.Pairwise.TrineHeightEnergyGap
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Data.Set.Finite.Lemmas
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# An attained minimum of the actual nonstationary strip energies

For fixed ends, the geometric period identity places all strip energies
in one affine integer lattice. Positivity therefore gives an actual
strip of least energy whenever a nonstationary strip exists. Minimizing
over the finite set of nonempty endpoint pairs gives a globally attained
positive energy gap. No compactness, regularity, or index hypothesis is
used, and the gap is the energy of an original nonstationary strip.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem exists_minimum_of_positive_discrete_periods
    {α : Type*} (energy : α → ℝ) {q : ℝ} (hq : 0 < q)
    (hpos : ∀ a, 0 < energy a)
    (hperiod : ∀ a b, ∃ k : ℤ, energy a - energy b = q * k)
    (hne : Nonempty α) :
    ∃ a : α, ∀ b : α, energy a ≤ energy b := by
  classical
  let v : α := Classical.choice hne
  let P : ℤ → Prop := fun k ↦ ∃ a : α, energy a = energy v + q * k
  have hBdd : ∃ b : ℤ, ∀ k : ℤ, P k → b ≤ k := by
    refine ⟨⌊-energy v / q⌋, fun k hk ↦ ?_⟩
    obtain ⟨a, ha⟩ := hk
    have hle : -energy v / q ≤ (k : ℝ) :=
      (div_le_iff₀ hq).2 (by have hp := (hpos a).le; rw [ha] at hp; linarith)
    exact_mod_cast (Int.floor_le (-energy v / q)).trans hle
  have hSome : ∃ k : ℤ, P k := ⟨0, v, by simp⟩
  obtain ⟨k, ⟨a, ha⟩, hMin⟩ := Int.exists_least_of_bdd hBdd hSome
  refine ⟨a, fun b ↦ ?_⟩
  obtain ⟨j, hj⟩ := hperiod b v
  have hb : energy b = energy v + q * j := by linarith
  have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hMin j ⟨b, hb⟩
  calc
    energy a = energy v + q * k := ha
    _ ≤ energy v + q * j := add_le_add le_rfl (mul_le_mul_of_nonneg_left hkj hq.le)
    _ = energy b := hb.symm

/-- Every nonempty fixed-ended family of actual nonstationary strips has
an energy minimizer. The input is only the prescribed Hamiltonian and an
actual nonstationary strip; the energy lattice is derived geometrically. -/
theorem exists_prescribedHeight_fixedEnds_minimum_energy
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (hne : ∃ u : Strip D input output, u.Nonstationary) :
    ∃ u : Strip D input output, u.Nonstationary ∧ 0 < u.energy ∧
      ∀ v : Strip D input output, v.Nonstationary → u.energy ≤ v.energy := by
  have hperiod (u v : {w : Strip D input output // w.Nonstationary}) :
      ∃ k : ℤ, u.val.energy - v.val.energy = (2 * Real.pi) * k := by
    exact ⟨nativePolygonTotalDegree (nativeLabelStrip u.val).polygonClass -
      nativePolygonTotalDegree (nativeLabelStrip v.val).polygonClass,
      nativeHeightStrip_energy_sub_eq_degree_sub ε D hH hε hπ
        (nativeLabelStrip u.val) (nativeLabelStrip v.val)⟩
  have hNonempty : Nonempty {u : Strip D input output // u.Nonstationary} := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨⟨u, hu⟩⟩
  obtain ⟨u, hMin⟩ := exists_minimum_of_positive_discrete_periods
    (fun u : {u : Strip D input output // u.Nonstationary} ↦ u.val.energy)
    (by positivity : 0 < 2 * Real.pi)
    (fun u ↦ u.val.energy_pos_of_nonstationary_hamiltonian u.property) hperiod hNonempty
  exact ⟨u.val, u.property, u.val.energy_pos_of_nonstationary_hamiltonian u.property,
    fun v hv ↦ hMin ⟨v, hv⟩⟩

/-- If an actual nonstationary strip exists, its global positive energy
minimum is attained by an original strip. The same number bounds every
nonstationary strip, for all sixteen ordered endpoint pairs. -/
theorem exists_prescribedHeight_nonstationary_minimum_energy
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hne : ∃ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary) :
    ∃ κ > (0 : ℝ),
      (∃ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary ∧ u.energy = κ) ∧
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary → κ ≤ u.energy := by
  classical
  let C := HamiltonianChord D globalTrine globalEquators
  let : Finite C :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv D ε hH hε hπ)
  let pairs : Set (C × C) :=
    {p | ∃ u : Strip D p.1 p.2, u.Nonstationary}
  have hPairs : pairs.Nonempty := by
    obtain ⟨input, output, u, hu⟩ := hne
    exact ⟨(input, output), u, hu⟩
  have hPairMin (p : pairs) :
      ∃ u : Strip D p.val.1 p.val.2, u.Nonstationary ∧ 0 < u.energy ∧
        ∀ v : Strip D p.val.1 p.val.2, v.Nonstationary → u.energy ≤ v.energy :=
    exists_prescribedHeight_fixedEnds_minimum_energy ε D hH hε hπ p.property
  choose u hu hpos hMin using hPairMin
  have hAll : (Set.univ : Set pairs).Nonempty := by
    obtain ⟨p, hp⟩ := hPairs
    exact ⟨⟨p, hp⟩, mem_univ _⟩
  obtain ⟨p, _, hpMin⟩ := Set.exists_min_image (Set.univ : Set pairs)
    (fun p ↦ (u p).energy) Set.finite_univ hAll
  refine ⟨(u p).energy, hpos p, ⟨p.val.1, p.val.2, u p, hu p, rfl⟩,
    fun input output v hv ↦ ?_⟩
  let r : pairs := ⟨(input, output), v, hv⟩
  exact (hpMin r (mem_univ r)).trans (hMin r v hv)

/-- The original nonstationary carrier is empty, or it has an attained
positive energy minimum. This alternative requires no supplied strip. -/
theorem prescribedHeight_nonstationary_empty_or_minimum_energy
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    (∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), ¬u.Nonstationary) ∨
    ∃ κ > (0 : ℝ),
      (∃ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary ∧ u.energy = κ) ∧
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary → κ ≤ u.energy := by
  classical
  by_cases hne : ∃ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary
  · exact Or.inr (exists_prescribedHeight_nonstationary_minimum_energy ε D hH hε hπ hne)
  · exact Or.inl (fun input output u hu ↦ hne ⟨input, output, u, hu⟩)

end JainFirst.Pairwise.TrineAmbient
