module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-!
# Index and energy bookkeeping for split products

The strip index is the index of the parametrized operator. A regular nonstationary strip
has a nonzero translation vector in its kernel, hence index at least one. A stationary
nondegenerate chord has index zero. These facts, rather than disc monotonicity, are the
inputs to the index-one argument: Hamiltonian strip energy need not equal a positive
multiple of its index. Disc monotonicity gives the analogous Maslov-two argument.

This file proves the integer, energy, and linear-operator arguments. It does not assert
that a particular geometric strip linearization has the requisite Fredholm realization.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Floer.SplitProduct

/-- Nonnegative integral indices summing to one have exactly one nonzero summand. -/
theorem index_one_iff {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    i + j = 1 ↔ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by
  omega

/-- For finitely many factors, index one singles out one index-one factor. -/
theorem unique_active_index {ι : Type*} [Fintype ι] (index : ι → ℤ)
    (hnonneg : ∀ i, 0 ≤ index i) (hsum : ∑ i, index i = 1) :
    ∃! i, index i = 1 ∧ ∀ j, j ≠ i → index j = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, index i ≠ 0 := by
    by_contra! h
    simp [h] at hsum
  have hi1 : index i = 1 := by
    have hle := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    rw [hsum] at hle
    have := hnonneg i
    omega
  have hrest (j : ι) (hji : j ≠ i) : index j = 0 := by
    have hle : index i + index j ≤ ∑ k, index k :=
      Finset.add_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i)
        (Finset.mem_univ j) hji.symm
    rw [hsum, hi1] at hle
    have := hnonneg j
    omega
  refine ⟨i, ⟨hi1, hrest⟩, fun j hj ↦ ?_⟩
  by_contra hji
  have := hrest j hji
  omega

/-- Zero energy in a factor identifies it as stationary whenever the factor energy
identity has this consequence. No unperturbed area-index identity is imposed on strips. -/
theorem inactive_of_index_zero {S : Type*} (index : S → ℤ) (energy : S → ℝ)
    (stationary : S → Prop) (hzero : ∀ u, index u = 0 → energy u = 0)
    (henergy : ∀ u, energy u = 0 → stationary u) {u : S} (hu : index u = 0) :
    stationary u :=
  henergy u (hzero u hu)

/-- The index-one dimension argument with an explicit zero-index stationarity premise. -/
theorem one_active_strip {S T : Type*} (i : S → ℤ) (j : T → ℤ)
    (s : S → Prop) (t : T → Prop) (hi : ∀ u, 0 ≤ i u) (hj : ∀ v, 0 ≤ j v)
    (hs : ∀ u, i u = 0 ↔ s u) (ht : ∀ v, j v = 0 ↔ t v)
    (u : S) (v : T) (hindex : i u + j v = 1) :
    (i u = 1 ∧ ¬s u ∧ t v) ∨ (s u ∧ j v = 1 ∧ ¬t v) := by
  rcases (index_one_iff (hi u) (hj v)).mp hindex with h | h
  · exact Or.inl ⟨h.1, fun hsu ↦ by have := (hs u).mpr hsu; omega,
      (ht v).mp h.2⟩
  · exact Or.inr ⟨(hs u).mp h.1, h.2,
      fun htv ↦ by have := (ht v).mpr htv; omega⟩

/-- The index-one locus is the disjoint union of the `(1,0)` and `(0,1)` loci.
This constructs the correspondence rather than presupposing a count identity. -/
def indexOneEquiv {S T : Type*} (i : S → ℤ) (j : T → ℤ)
    (hi : ∀ u, 0 ≤ i u) (hj : ∀ v, 0 ≤ j v) :
    {uv : S × T // i uv.1 + j uv.2 = 1} ≃
      ({u : S // i u = 1} × {v : T // j v = 0}) ⊕
        ({u : S // i u = 0} × {v : T // j v = 1}) where
  toFun uv := by
    classical
    by_cases h : i uv.val.1 = 1
    · exact .inl (⟨uv.val.1, h⟩, ⟨uv.val.2, by have := uv.property; omega⟩)
    · have hc := (index_one_iff (hi uv.val.1) (hj uv.val.2)).mp uv.property
      exact .inr (⟨uv.val.1, by omega⟩, ⟨uv.val.2, by omega⟩)
  invFun
    | .inl uv => ⟨(uv.1.val, uv.2.val), by rw [uv.1.property, uv.2.property]; omega⟩
    | .inr uv => ⟨(uv.1.val, uv.2.val), by rw [uv.1.property, uv.2.property]; omega⟩
  left_inv uv := by
    classical
    by_cases h : i uv.val.1 = 1 <;> simp [h]
  right_inv uv := by
    classical
    rcases uv with uv | uv
    · simp [uv.1.property]
    · have h : i uv.1.val ≠ 1 := by rw [uv.1.property]; omega
      simp [h]

/-- A stationary complementary map contributes no extra translation parameter. -/
theorem translation_pair_left {M N T : Type*} (u v : ℝ → T → M) (x : T → N) :
    (∃ a : ℝ, ∀ s t, (u s t, x t) = (v (s + a) t, x t)) ↔
      ∃ a : ℝ, ∀ s t, u s t = v (s + a) t := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun s t ↦ congrArg Prod.fst (ha s t)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun s t ↦ Prod.ext (ha s t) rfl⟩

/-- The same translation statement for an active second factor. -/
theorem translation_pair_right {M N T : Type*} (x : T → M) (u v : ℝ → T → N) :
    (∃ a : ℝ, ∀ s t, (x t, u s t) = (x t, v (s + a) t)) ↔
      ∃ a : ℝ, ∀ s t, u s t = v (s + a) t := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun s t ↦ congrArg Prod.snd (ha s t)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, fun s t ↦ Prod.ext rfl (ha s t)⟩

/-- Positive disc area and common monotonicity force positive Maslov index. -/
theorem positive_maslov_of_positive_area {τ area : ℝ} {μ : ℤ}
    (hτ : 0 < τ) (harea : 0 < area) (hmono : area = τ * μ) : 0 < μ := by
  have h : (0 : ℝ) < μ := (mul_pos_iff_of_pos_left hτ).mp (hmono ▸ harea)
  exact_mod_cast h

/-- Maslov-two products of discs with minimum positive Maslov index two have only one
positive-area factor. Zero-area stationarity is kept explicit. -/
theorem one_active_disc {μ ν : ℤ} {a b τ : ℝ} (hτ : 0 < τ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : a = τ * μ) (hν : b = τ * ν)
    (hminμ : 0 < μ → 2 ≤ μ) (_hminν : 0 < ν → 2 ≤ ν) (hsum : μ + ν = 2) :
    (μ = 2 ∧ ν = 0 ∧ b = 0) ∨ (μ = 0 ∧ ν = 2 ∧ a = 0) := by
  have hμ0 : 0 ≤ μ := by
    have : (0 : ℝ) ≤ μ := (mul_nonneg_iff_of_pos_left hτ).mp (hμ ▸ ha)
    exact_mod_cast this
  have hν0 : 0 ≤ ν := by
    have : (0 : ℝ) ≤ ν := (mul_nonneg_iff_of_pos_left hτ).mp (hν ▸ hb)
    exact_mod_cast this
  by_cases h : μ = 0
  · right
    refine ⟨h, by omega, ?_⟩
    simp [h] at hμ
    exact hμ
  · left
    have hμ2 := hminμ (by omega)
    have hν' : ν = 0 := by omega
    exact ⟨by omega, hν', by simpa [hν'] using hν⟩

/-- Common-constant monotonicity is preserved by summing areas and indices. -/
theorem monotonicity_add {a b τ : ℝ} {μ ν : ℤ}
    (ha : a = τ * μ) (hb : b = τ * ν) : a + b = τ * (μ + ν : ℤ) := by
  rw [Int.cast_add, mul_add, ← ha, ← hb]

/-- The parity of the actual totally-real-loop Maslov index adds under products.
The integral direct-sum theorem is reused from the pinned Tau Ceti checkout. -/
theorem maslovParity_prod {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (a : TauCeti.TotallyRealLoop V) (b : TauCeti.TotallyRealLoop W) :
    ((a.prod b).maslovIndex : ZMod 2) = (a.maslovIndex : ZMod 2) + (b.maslovIndex : ZMod 2) := by
  rw [TauCeti.TotallyRealLoop.maslovIndex_prod, Int.cast_add]

section Operators

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Surjective factor linearizations give a surjective block linearization. -/
theorem regular_prod (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (hD : Function.Surjective D) (hD' : Function.Surjective D') :
    Function.Surjective (D.prodMap D') := by
  rintro ⟨y, y'⟩
  obtain ⟨x, rfl⟩ := hD y
  obtain ⟨x', rfl⟩ := hD' y'
  exact ⟨(x, x'), rfl⟩

/-- The index of an actual block Fredholm linearization is the sum of the factor indices. -/
theorem fredholm_index_prod (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (hD : D.IsFredholm) (hD' : D'.IsFredholm) :
    (D.prodMap D').index = D.index + D'.index := by
  have := hD.finite_ker
  have := hD.finite_coker
  have := hD'.finite_ker
  have := hD'.finite_coker
  exact D.index_prodMap D'

/-- A regular Fredholm operator has nonnegative index. -/
theorem regular_index_nonneg (D : E →L[ℝ] F) (hD : Function.Surjective D) :
    0 ≤ D.index := by
  rw [D.index_of_surjective hD]
  positivity

/-- A nonzero translation direction makes the index of a regular Fredholm operator positive. -/
theorem regular_index_pos (D : E →L[ℝ] F) (hD : D.IsFredholm)
    (hsurj : Function.Surjective D) (ξ : E) (hξ : ξ ≠ 0) (hker : D ξ = 0) :
    0 < D.index := by
  have := hD.finite_ker
  have hne : (⟨ξ, hker⟩ : D.ker) ≠ 0 := fun h ↦ hξ (congrArg Subtype.val h)
  let : Nontrivial D.ker := nontrivial_of_ne _ _ hne
  rw [D.index_of_surjective hsurj]
  exact_mod_cast Module.finrank_pos (R := ℝ) (M := D.ker)

end Operators

end JainFirst.Floer.SplitProduct
