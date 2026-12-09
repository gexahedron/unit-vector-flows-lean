module

public import JainFirst.Pairwise.DiscreteLaurentCounts

/-!
# Finite unions of complete Laurent families

A finite collection of summable families may have infinite individual
carriers. Its disjoint union is still summable. When every term is a
nonzero monomial, summability recovers precisely the lower degree bound
and finite degree fibres used by the native counts.
-/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators Classical

namespace JainFirst.Pairwise.DiscreteLaurentCounts

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] {A : I → Type*}

/-- Combine all terms in finitely many complete families, retaining their
disjoint-union carrier. No individual carrier is assumed finite. -/
def finiteSigmaFamily (s : ∀ i, HahnSeries.SummableFamily ℤ R (A i)) :
    HahnSeries.SummableFamily ℤ R (Σ i, A i) :=
  ∑ i, (s i).embDomain ⟨Sigma.mk i, fun _ _ h ↦ by cases h; rfl⟩

@[simp] theorem finiteSigmaFamily_apply
    (s : ∀ i, HahnSeries.SummableFamily ℤ R (A i)) (i : I) (a : A i) :
    finiteSigmaFamily s ⟨i, a⟩ = s i a := by
  classical
  let ev : HahnSeries.SummableFamily ℤ R (Σ i, A i) →+ LaurentSeries R :=
    { toFun := fun t ↦ t ⟨i, a⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev (∑ j, (s j).embDomain
    ⟨Sigma.mk j, fun _ _ h ↦ by cases h; rfl⟩) = _
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · exact HahnSeries.SummableFamily.embDomain_image _ _
  · intro j _ hji
    apply HahnSeries.SummableFamily.embDomain_of_notMem_range
    rintro ⟨b, hb⟩
    exact hji (congrArg Sigma.fst hb)
  · simp

theorem finiteSigmaFamily_hsum
    (s : ∀ i, HahnSeries.SummableFamily ℤ R (A i)) :
    (finiteSigmaFamily s).hsum = ∑ i, (s i).hsum := by
  unfold finiteSigmaFamily
  rw [← HahnSeries.SummableFamily.lsum_apply, map_sum]
  simp only [HahnSeries.SummableFamily.lsum_apply,
    HahnSeries.SummableFamily.hsum_embDomain]

variable {α : Type*} [Nontrivial R]

/-- For unit monomials, summability itself gives the degree hypotheses of
the complete count. These conditions need not be supplied a second time. -/
theorem degree_support_of_monomialFamily
    (degree : α → ℤ) (weight : α → Rˣ)
    (s : HahnSeries.SummableFamily ℤ R α)
    (hs : ∀ a, s a = HahnSeries.single (degree a) (weight a : R)) :
    BddBelow (range degree) ∧ ∀ n : ℤ, {a | degree a = n}.Finite := by
  have hpwo : (range degree).IsPWO := s.isPWO_iUnion_support.mono <| by
    rintro n ⟨a, rfl⟩
    apply mem_iUnion.mpr
    refine ⟨a, ?_⟩
    change (s a).coeff (degree a) ≠ 0
    simp [hs a]
  refine ⟨?_, fun n ↦ (s.finite_co_support n).subset ?_⟩
  · by_cases hn : (range degree).Nonempty
    · exact ⟨hpwo.isWF.min hn, fun n hn' ↦ hpwo.isWF.min_le hn hn'⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact bddBelow_empty
  · intro a ha
    change degree a = n at ha
    change (s a).coeff n ≠ 0
    simp [hs a, ha]

end JainFirst.Pairwise.DiscreteLaurentCounts
