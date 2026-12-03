module

public import JainFirst.Pairwise.TrineNativeAreaPeriods
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.SignedSquareEndpointGauge
public import JainFirst.Floer.StripQuotientClass

/-!
# Energy of closed chains of actual trine strips

The original signed class boundary and Hamiltonian end integrals telescope
along a matched finite chain. A closed chain therefore has energy in
`2πℤ`. If it contains a nonstationary strip, its energy is at least `2π`.
This uses neither regularity nor an index-additivity assumption.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "P" => PolygonClass (TopCat.of TrineProduct)
  (stripLabels globalTrine globalEquators)

/-- The literal signed endpoint chain of an original trine chord. -/
def trineChordEndChain {D : StripData trineProductForm}
    (c : HamiltonianChord D globalTrine globalEquators) :
    (polygonComplex (TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators)).X 1 :=
  signedChordEndChain (stripLabels globalTrine globalEquators) false true
    c.val c.property.1 c.property.2.1

/-- The original strip class has the actual input-minus-output chain boundary. -/
theorem trineStrip_boundary_eq_endChain_sub {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) :
    PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) u.polygonClass =
      trineChordEndChain input - trineChordEndChain output := by
  rw [u.polygonClass_eq_signedSquareClass,
    signedSquareClass_boundary_eq_endChain_sub]
  have hi : signedSquareEnd u.map 1 = input.val := ContinuousMap.ext u.atInput
  have ho : signedSquareEnd u.map 0 = output.val := ContinuousMap.ext u.atOutput
  simp only [hi, ho, trineChordEndChain]

/-- A finite matched family telescopes in any additive endpoint invariant. -/
theorem trine_chain_sum_sub {G : Type} [AddCommGroup G] {N : ℕ}
    (a b : Fin (N + 1) → G)
    (hMatch : ∀ i : Fin N, a i.castSucc = b i.succ) :
    (∑ i, (a i - b i)) = a (Fin.last N) - b 0 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc a, Fin.sum_univ_succ b]
  simp_rw [hMatch]
  abel

/-- The signed boundary of the actual class sum retains precisely the two
external chord chains. -/
theorem trineStripChain_boundary {D : StripData trineProductForm} {N : ℕ}
    (input output : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (input i) (output i))
    (hMatch : ∀ i : Fin N, input i.castSucc = output i.succ) :
    PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) (∑ i, (u i).polygonClass) =
      trineChordEndChain (input (Fin.last N)) - trineChordEndChain (output 0) := by
  rw [map_sum]
  calc
    _ = ∑ i, (trineChordEndChain (input i) - trineChordEndChain (output i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact trineStrip_boundary_eq_endChain_sub (u i)
    _ = _ := trine_chain_sum_sub _ _ (fun i ↦ congrArg trineChordEndChain (hMatch i))

/-- For prescribed first height the original Hamiltonian end contributions
telescope along every actual matched chain. -/
theorem prescribedHeight_stripChain_area_eq_energy_sub_ends
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {N : ℕ}
    (input output : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (input i) (output i))
    (hMatch : ∀ i : Fin N, input i.castSucc = output i.succ) :
    trineNativeClassArea (∑ i, (u i).polygonClass) =
      (∑ i, (u i).energy) -
        ((input (Fin.last N)).hamiltonianIntegral - (output 0).hamiltonianIntegral) := by
  have hArea (i : Fin (N + 1)) :
      trineNativeClassArea (u i).polygonClass =
        (u i).energy - ((input i).hamiltonianIntegral - (output i).hamiltonianIntegral) := by
    obtain ⟨oi, bi, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ (input i)
    obtain ⟨oo, bo, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ (output i)
    exact trineNativeClassArea_eq_energy_sub_hamiltonian (u i) ho hi
  rw [map_sum]
  simp_rw [hArea]
  rw [Finset.sum_sub_distrib, trine_chain_sum_sub _ _
    (fun i ↦ congrArg HamiltonianChord.hamiltonianIntegral (hMatch i))]

/-- Every closed matched chain of original prescribed-height strips has
total energy in the actual relative-disc period lattice. -/
theorem prescribedHeight_closedStripChain_energy_period
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {N : ℕ}
    (input output : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (input i) (output i))
    (hMatch : ∀ i : Fin N, input i.castSucc = output i.succ)
    (hClosed : input (Fin.last N) = output 0) :
    ∃ k : ℤ, (∑ i, (u i).energy) = (2 * Real.pi) * k := by
  have hBoundary : PolygonClass.boundary (X := TopCat.of TrineProduct)
      (stripLabels globalTrine globalEquators) (∑ i, (u i).polygonClass) = 0 := by
    rw [trineStripChain_boundary input output u hMatch, hClosed, sub_self]
  obtain ⟨k, hk⟩ := trineNativeClassArea_period_of_boundary_zero _ hBoundary
  rw [prescribedHeight_stripChain_area_eq_energy_sub_ends ε D hH hε hπ input output u hMatch,
    hClosed, sub_self, sub_zero] at hk
  exact ⟨k, hk⟩

/-- A closed chain containing one nonstationary actual strip costs at least
the first relative-disc period. No index or genericity hypothesis is used. -/
theorem prescribedHeight_closedStripChain_two_pi_le_energy
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {N : ℕ}
    (input output : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (u : ∀ i, Strip D (input i) (output i))
    (hMatch : ∀ i : Fin N, input i.castSucc = output i.succ)
    (hClosed : input (Fin.last N) = output 0)
    (hNonstationary : ∃ i, (u i).Nonstationary) :
    2 * Real.pi ≤ ∑ i, (u i).energy := by
  obtain ⟨i, hi⟩ := hNonstationary
  have hpos : 0 < ∑ j, (u j).energy :=
    ((u i).energy_pos_of_nonstationary_hamiltonian hi).trans_le
      (Finset.single_le_sum (fun j _ ↦ (u j).energy_nonneg) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := prescribedHeight_closedStripChain_energy_period
    ε D hH hε hπ input output u hMatch hClosed
  have hkpos : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
  have hki : (0 : ℤ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  nlinarith [Real.pi_pos]

end JainFirst.Pairwise.TrineAmbient
