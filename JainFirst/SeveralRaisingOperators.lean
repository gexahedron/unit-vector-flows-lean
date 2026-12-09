module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Push

/-!
# Several filtered raising operators

A differential that commutes with enough filtered raising operators and kills
all degree-zero basis vectors is zero. No pairwise commutation between the
raising operators is required. This is the finite algebra needed to apply
one-sided infinitesimal local coefficients directly to a product of trines.

The native Floer identities, Morse comparison, and filtration bounds remain
geometric inputs, rather than axioms of this file.
-/

@[expose] public section
namespace SeveralRaisingOperators

section General

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A natural-number filtration and enough predecessor relations suffice to
annihilate the entire basis. The operators `Q j` need only commute with `D`. -/
theorem eq_zero_of_filtered_predecessors
    (b : Module.Basis I K V) (degree : I → ℕ)
    (D : V →ₗ[K] V) (Q : J → V →ₗ[K] V)
    (hcomm : ∀ j w, D (Q j w) = Q j (D w))
    (hzero : ∀ i, degree i = 0 → D (b i) = 0)
    (hpred : ∀ i, 0 < degree i → ∃ j k c,
      degree k < degree i ∧ c ≠ (0 : K) ∧
      Q j (b k) - c • b i ∈
        Submodule.span K (b '' {l | degree l < degree i})) :
    D = 0 := by
  have hkill : ∀ n i, degree i = n → D (b i) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      by_cases hn : n = 0
      · exact hzero i (hi.trans hn)
      · obtain ⟨j, k, c, hk, hc, hraise⟩ := hpred i (by omega)
        have hlower : Submodule.span K (b '' {l | degree l < degree i}) ≤
            LinearMap.ker D := by
          apply Submodule.span_le.mpr
          rintro w ⟨l, hl, rfl⟩
          change degree l < degree i at hl
          exact ih (degree l) (by omega) l rfl
        have hm := hlower hraise
        change D (Q j (b k) - c • b i) = 0 at hm
        have hprev : D (b k) = 0 := ih (degree k) (by omega) k rfl
        rw [map_sub, hcomm, hprev, map_zero, map_smul, zero_sub] at hm
        exact (smul_eq_zero.mp (neg_eq_zero.mp hm)).resolve_left hc
  apply b.ext
  intro i
  exact hkill (degree i) i rfl

/-- A comparison from a perfect complex is invertible when it has a left
inverse and both chain spaces have the same finite dimension. This eliminates
the need for a diagonal comparison when Morse degrees have multiplicity. -/
theorem eq_zero_of_comp_eq_zero_of_leftInverse [FiniteDimensional K V]
    (D F G : V →ₗ[K] V)
    (hGF : ∀ x, G (F x) = x) (hDF : ∀ x, D (F x) = 0) :
    D = 0 := by
  have hinj : Function.Injective F := fun x y h => by
    simpa only [hGF] using congrArg G h
  have hsurj := LinearMap.surjective_of_injective hinj
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  exact hDF y

end General

section ProductIndices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total Morse degree for a product of projective Morse bases. -/
def totalDegree {n : ℕ} (a : ι → Fin (n + 1)) : ℕ := ∑ i, (a i).val

/-- Every positive-degree product basis vector has a predecessor obtained by
lowering just one coordinate. -/
theorem exists_predecessor {n : ℕ} (a : ι → Fin (n + 1))
    (ha : 0 < totalDegree a) :
    ∃ (j : ι) (k : Fin n) (p : ι → Fin (n + 1)),
      p j = k.castSucc ∧ a = Function.update p j k.succ ∧
      totalDegree p + 1 = totalDegree a := by
  classical
  have hex : ∃ j, 0 < (a j).val := by
    by_contra hn
    push Not at hn
    have hz : ∀ j, (a j).val = 0 := fun j => Nat.eq_zero_of_le_zero (hn j)
    simp [totalDegree, hz] at ha
  obtain ⟨j, hj⟩ := hex
  let k : Fin n := ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
  let p : ι → Fin (n + 1) := Function.update a j k.castSucc
  have hsucc : k.succ = a j := by
    apply Fin.ext
    dsimp [k]
    omega
  refine ⟨j, k, p, ?_, ?_, ?_⟩
  · simp [p]
  · dsimp [p]
    rw [Function.update_idem, hsucc, Function.update_eq_self]
  · have hsum : totalDegree a =
        (∑ i ∈ Finset.univ.erase j, (a i).val) + (a j).val := by
      exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
    have hpsum : totalDegree p =
        (∑ i ∈ Finset.univ.erase j, (a i).val) + k.val := by
      unfold totalDegree
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [p, Function.update_self, Fin.val_castSucc]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hsum, hpsum]
    dsimp [k]
    omega

end ProductIndices

section ProductVanishing

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι] [DecidableEq ι]

/-- Direct product nonvanishing uses one separate raising operator per factor.
Neither a tensor-product Floer differential nor commutation between distinct
raising operators is an input. -/
theorem eq_zero_of_product_raising {n : ℕ}
    (b : Module.Basis (ι → Fin (n + 1)) K V)
    (D : V →ₗ[K] V) (Q : ι → V →ₗ[K] V)
    (hcomm : ∀ j w, D (Q j w) = Q j (D w))
    (hzero : D (b (fun _ => 0)) = 0)
    (hraise : ∀ (j : ι) (k : Fin n) (p : ι → Fin (n + 1)),
      p j = k.castSucc → ∃ c : K, c ≠ 0 ∧
      Q j (b p) - c • b (Function.update p j k.succ) ∈
        Submodule.span K (b '' {l | totalDegree l < totalDegree p + 1})) :
    D = 0 := by
  apply eq_zero_of_filtered_predecessors b totalDegree D Q hcomm
  · intro a ha
    have hz : a = fun _ => 0 := by
      funext i
      apply Fin.ext
      have hi : (a i).val ≤ totalDegree a := by
        exact Finset.single_le_sum (f := fun j => (a j).val)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Fin.val_zero]
      omega
    simpa [hz] using hzero
  · intro a ha
    obtain ⟨j, k, p, hpj, hpa, hdeg⟩ := exists_predecessor a ha
    obtain ⟨c, hc, hr⟩ := hraise j k p hpj
    refine ⟨j, p, c, by omega, hc, ?_⟩
    simpa only [← hpa, hdeg] using hr

end ProductVanishing

end SeveralRaisingOperators
