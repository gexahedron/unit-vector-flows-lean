module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Changing the incidence order at one vertex

The two ordinary chord sets may be different types. They use the same
auxiliary chord space, with the same operator, and the same function of
the three ordered coefficients. No nilpotence of a differential is used.
-/

@[expose] public noncomputable section

open Function Matrix
open scoped BigOperators

namespace JainFirst.Pairwise.VertexOrder

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {X X' Y V K : Type} [Field K] [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype Y]

/-- Every nonzero entry of a positive power gives at least that many
different endpoints reachable from the input. -/
theorem nilpotent_of_acyclic (B : Matrix X X K)
    (acyclic : ∀ x, ¬ Relation.TransGen (fun u v ↦ B v u ≠ 0) x x) :
    IsNilpotent B := by
  let r (x y : X) := B y x ≠ 0
  have reach (n : ℕ) (x y : X) (h : (B ^ (n + 1)) y x ≠ 0) :
      ∃ s : Finset X, s.card = n + 1 ∧ y ∈ s ∧
        ∀ z ∈ s, Relation.TransGen r x z ∧ (z = y ∨ Relation.TransGen r z y) := by
    induction n generalizing y with
    | zero =>
      rw [pow_one] at h
      refine ⟨{y}, Finset.card_singleton _, Finset.mem_singleton_self _, ?_⟩
      intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨.single h, Or.inl rfl⟩
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply] at h
      have hex : ∃ t, B y t ≠ 0 ∧ (B ^ (n + 1)) t x ≠ 0 := by
        by_contra hn
        apply h
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : B y t = 0
        · rw [ht, zero_mul]
        · have hz : (B ^ (n + 1)) t x = 0 := by
            by_contra e
            exact hn ⟨t, ht, e⟩
          rw [hz, mul_zero]
      obtain ⟨t, ht, he⟩ := hex
      obtain ⟨s, hn, hts, hs⟩ := ih t he
      have hy (z : X) (hz : z ∈ s) : Relation.TransGen r z y := by
        rcases (hs z hz).2 with rfl | e
        · exact .single ht
        · exact e.tail ht
      have hys : y ∉ s := fun hmem ↦ acyclic y (hy y hmem)
      refine ⟨insert y s, ?_, Finset.mem_insert_self _ _, ?_⟩
      · rw [Finset.card_insert_of_notMem hys, hn]
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hmem
        · exact ⟨(hs t hts).1.tail ht, Or.inl rfl⟩
        · exact ⟨(hs z hmem).1, Or.inr (hy z hmem)⟩
  refine ⟨Fintype.card X + 1, ?_⟩
  ext y x
  change _ = (0 : K)
  by_contra h
  obtain ⟨s, hn, _⟩ := reach (Fintype.card X) x y h
  exact Nat.not_succ_le_self _ (hn ▸ s.card_le_univ)

/-- Acyclicity for the actual error, the based homotopy identity and the
chord bound imply that the forward comparison is an isomorphism. -/
theorem comparison_bijective (d h : Matrix X X K) (I : Matrix Y X K) (R : Matrix X Y K)
    (homotopy : R * I = 1 + (d * h + h * d))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x x)
    (card : Fintype.card Y ≤ Fintype.card X) :
    Bijective I.mulVec := by
  have unit : IsUnit (R * I) := by
    rw [homotopy]
    exact (nilpotent_of_acyclic _ acyclic).isUnit_one_add
  have inj : Injective I.mulVecLin := by
    intro x y he
    apply (Matrix.mulVec_injective_iff_isUnit.mpr unit)
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg R.mulVec he
  have dim : Module.finrank K (X → K) = Module.finrank K (Y → K) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) ?_
    simpa only [Module.finrank_pi] using card
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

private theorem transport (d : Matrix X X K) (I : Matrix Y X K)
    (Q : Matrix Y Y K) (c : K) (hI : Surjective I.mulVec)
    (chain : Q * I = I * d) (sq : d * d = c • (1 : Matrix X X K))
    (w : Y → K) : Q *ᵥ Q *ᵥ w = c • w := by
  obtain ⟨v, rfl⟩ := hI w
  rw [mulVec_mulVec v Q I, chain, ← mulVec_mulVec, mulVec_mulVec _ Q I, chain,
    ← mulVec_mulVec, mulVec_mulVec v d d, sq, smul_mulVec, one_mulVec, mulVec_smul]

variable [Fintype V]

/-- The selected local function is unchanged by a change of incidence
order at one vertex. The proof works for arbitrary triples there. All
other triples agree term by term, with no identification of source bases. -/
theorem incidence_order {U : Type} [Nonempty X] (v : V) (q : (Fin 3 → U) → K)
    (a b : V → Fin 3 → U) (fixed : ∀ w, w ≠ v → a w = b w)
    (d h : Matrix X X K) (I : Matrix Y X K) (R : Matrix X Y K)
    (d' h' : Matrix X' X' K) (I' : Matrix Y X' K) (R' : Matrix X' Y K)
    (Q : Matrix Y Y K)
    (chain : Q * I = I * d) (chain' : Q * I' = I' * d')
    (homotopy : R * I = 1 + (d * h + h * d))
    (homotopy' : R' * I' = 1 + (d' * h' + h' * d'))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun u w ↦ (d * h + h * d) w u ≠ 0) x x)
    (acyclic' : ∀ x, ¬ Relation.TransGen (fun u w ↦ (d' * h' + h' * d') w u ≠ 0) x x)
    (card : Fintype.card Y ≤ Fintype.card X) (card' : Fintype.card Y ≤ Fintype.card X')
    (sq : d * d = (∑ w, q (a w)) • (1 : Matrix X X K))
    (sq' : d' * d' = (∑ w, q (b w)) • (1 : Matrix X' X' K)) :
    q (a v) = q (b v) := by
  classical
  have hI := comparison_bijective d h I R homotopy acyclic card
  have hI' := comparison_bijective d' h' I' R' homotopy' acyclic' card'
  have eq (w : Y → K) : (∑ u, q (a u)) • w = (∑ u, q (b u)) • w :=
    (transport d I Q _ hI.2 chain sq w).symm.trans (transport d' I' Q _ hI'.2 chain' sq' w)
  have he : (∑ u, q (a u)) = ∑ u, q (b u) := by
    have e := eq (I *ᵥ (fun _ ↦ 1))
    rw [← mulVec_smul, ← mulVec_smul] at e
    obtain ⟨x⟩ := ‹Nonempty X›
    simpa using congrFun (hI.1 e) x
  have rest : (∑ w ∈ Finset.univ.erase v, q (a w)) =
      ∑ w ∈ Finset.univ.erase v, q (b w) :=
    Finset.sum_congr rfl fun w hw ↦ congrArg q (fixed w (Finset.mem_erase.mp hw).1)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (fun u ↦ q (b u)) (Finset.mem_univ v), rest] at he
  exact add_right_cancel he

end JainFirst.Pairwise.VertexOrder
