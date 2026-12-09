module

public import JainFirst.EquatorTorusDisc

/-!
# One active factor in Maslov-two product discs

The finite-sum argument only uses nonnegative factor indices, a lower bound of two
on positive factor indices, and the equivalence between index zero and constancy.
Those geometric hypotheses are explicit in the general product statement.
For product equators they are discharged using the proved hemisphere classification.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators

namespace JainFirst

/-- Nonnegative factor indices with minimum positive value at least two and total
two have exactly one nonzero factor. -/
theorem maslovTwo_unique_active_index {ι : Type*} [Fintype ι] (μ : ι → ℤ)
    (hnonneg : ∀ i, 0 ≤ μ i) (hmin : ∀ i, 0 < μ i → 2 ≤ μ i)
    (hsum : ∑ i, μ i = 2) :
    ∃ i, μ i = 2 ∧ ∀ j, j ≠ i → μ j = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < μ i := by
    by_contra! h
    have hz : ∀ i, μ i = 0 := fun i ↦ le_antisymm (h i) (hnonneg i)
    simp [hz] at hsum
  have hi2 : μ i = 2 := by
    have hle := Finset.single_le_sum (f := μ) (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    have hge := hmin i hi
    omega
  refine ⟨i, hi2, fun j hji ↦ ?_⟩
  have hle : ∑ k ∈ ({i, j} : Finset ι), μ k ≤ ∑ k, μ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ ↦ hnonneg k)
  rw [Finset.sum_insert (by simpa using hji.symm), Finset.sum_singleton,
    hi2, hsum] at hle
  have hj := hnonneg j
  omega

/-- Product splitting from per-factor positivity. The function `μ` consists of the
actual factor indices, and `C` must express constancy of the factor maps. -/
theorem maslovTwo_one_nonconstant_factor {ι : Type*} [Fintype ι]
    (μ : ι → ℤ) (C : ι → Prop) (hnonneg : ∀ i, 0 ≤ μ i)
    (hmin : ∀ i, 0 < μ i → 2 ≤ μ i) (hzero : ∀ i, C i ↔ μ i = 0)
    (hsum : ∑ i, μ i = 2) :
    ∃ i, μ i = 2 ∧ ¬ C i ∧ ∀ j, j ≠ i → C j := by
  obtain ⟨i, hi, hj⟩ := maslovTwo_unique_active_index μ hnonneg hmin hsum
  refine ⟨i, hi, fun hc ↦ ?_, fun j hji ↦ (hzero j).2 (hj j hji)⟩
  have hz := (hzero i).1 hc
  omega

/-- A factor whose every Maslov value is divisible by four cannot be the active
factor of a Maslov-two product disc. -/
theorem maslovTwo_active_not_four_divisible {ι : Type*} (μ : ι → ℤ) {i : ι}
    (hi : μ i = 2) {A : Set ι} (hfour : ∀ j ∈ A, 4 ∣ μ j) : i ∉ A := by
  intro hA
  have h := hfour i hA
  rw [hi] at h
  norm_num at h

namespace EquatorDisc

/-- Agreement on the closed source identifies the actual relative classes. -/
theorem relClass_eq_of_eqOn {u v : EquatorDisc}
    (h : EqOn u v (closedBall 0 1)) : u.relClass = v.relClass := by
  have hp : u.pairMap = v.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun z ↦ h (TrineHolomorphicDisc.diskComplexParameter_mem z)
  rw [relClass, relClass, hp]

/-- For every product-holomorphic equator disc, index zero is equivalent to constancy
on the closed source. -/
theorem maslov_zero_iff_constant (u : EquatorDisc) :
    equatorRelativeMaslov u.relClass = 0 ↔
      ∃ c : Circle, EqOn u (EquatorDisc.const c) (closedBall 0 1) := by
  constructor
  · intro h
    let d₀ : ℤ := hemisphereDegree false u.relClass
    let d₁ : ℤ := hemisphereDegree true u.relClass
    have h₀ : 0 ≤ d₀ := u.hemisphereDegree_nonneg false
    have h₁ : 0 ≤ d₁ := u.hemisphereDegree_nonneg true
    have hs : 2 * (d₀ + d₁) = 0 :=
      (equatorRelativeMaslov_eq_hemisphereDegrees u.relClass).symm.trans h
    exact u.exists_eqOn_const (show d₀ = 0 by omega) (show d₁ = 0 by omega)
  · rintro ⟨c, hc⟩
    rw [relClass_eq_of_eqOn hc, equatorRelativeMaslov_eq_hemisphereDegrees]
    erw [hemisphereDegree_const, hemisphereDegree_const]
    norm_num

end EquatorDisc

/-- A Maslov-two disc on the Clifford torus is nonconstant in exactly one sphere
factor. All positivity and index-zero constancy inputs are proved for these factors. -/
theorem EquatorTorusDisc.maslovTwo_one_nonconstant_factor {n : ℕ}
    (u : EquatorTorusDisc n) (hμ : equatorTorusRelativeMaslov n u.relClass = 2) :
    ∃ i : Fin n,
      equatorRelativeMaslov (u i).relClass = 2 ∧
      ¬ (∃ c : Circle, EqOn (u i) (EquatorDisc.const c) (closedBall 0 1)) ∧
      ∀ j, j ≠ i → ∃ c : Circle, EqOn (u j) (EquatorDisc.const c) (closedBall 0 1) := by
  let μ (i : Fin n) : ℤ := equatorRelativeMaslov (u i).relClass
  have hfactor (i : Fin n) : μ i = 2 *
      ((hemisphereDegree false (u i).relClass : ℤ) +
        (hemisphereDegree true (u i).relClass : ℤ)) :=
    equatorRelativeMaslov_eq_hemisphereDegrees _
  have hn (i : Fin n) : 0 ≤ μ i := by
    rw [hfactor]
    exact mul_nonneg (by norm_num)
      (add_nonneg ((u i).hemisphereDegree_nonneg false) ((u i).hemisphereDegree_nonneg true))
  have hm (i : Fin n) (hi : 0 < μ i) : 2 ≤ μ i := by rw [hfactor] at hi ⊢; omega
  have hs : ∑ i, μ i = 2 := by
    have he : (equatorTorusRelativeMaslov n u.relClass : ℤ) = ∑ i, μ i := by
      change (∑ i : Fin n, equatorRelativeMaslov.hom.comp
        (TopPair.singularHomologyMap (equatorTorusProjection i) (ModuleCat.of ℤ ℤ) 2).hom)
          u.relClass = _
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change equatorRelativeMaslov
          (TopPair.singularHomologyMap (equatorTorusProjection i)
            (ModuleCat.of ℤ ℤ) 2 u.relClass) = μ i
        rw [u.map_relClass]
    exact he.symm.trans hμ
  exact JainFirst.maslovTwo_one_nonconstant_factor μ _ hn hm
    (fun i ↦ (EquatorDisc.maslov_zero_iff_constant (u i)).symm) hs

end JainFirst
