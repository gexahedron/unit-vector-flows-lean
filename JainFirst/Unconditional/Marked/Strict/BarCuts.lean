module

public import TauCeti.LinearAlgebra.TensorCoalgebra.CoalgHom
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation
public import JainFirst.ParityAInfinityFunctor

/-!
# Subword induction and cut expansions in the reduced tensor coalgebra

Two statements about the reduced tensor coalgebra of an arbitrary module, used to pass
between bar coalgebras and the path equations of parity A∞ categories and functors.

* `subword_eq_zero_of_letter`: a linear map satisfying a twisted co-Leibniz rule along two
  coalgebra maps vanishes on every block of a fixed tuple once its letter part does.  This
  covers differences of coalgebra maps, intertwining defects `φ ∘ D − D' ∘ φ`, and squares of
  coderivations in characteristic two.
* `coalgHom_subword_eq_sum_cuts`: the Taylor expansion `coalgHom τ` of a word is the sum, over
  all decompositions into consecutive nonempty blocks (`FunctorComponents.Cuts`), of the words of
  the values of `τ` on the blocks.
-/

public noncomputable section

open scoped TensorProduct BigOperators
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory

namespace JainFirst.Unconditional.Marked.Strict

universe uK uM uN

variable {K : Type uK} [CommRing K] [CharP K 2] {M : Type uM} [AddCommGroup M] [Module K M]
  {N : Type uN} [AddCommGroup N] [Module K N]

omit [AddCommGroup M] [Module K M] in
/-- In characteristic two every element of a module is its own negative. -/
theorem add_self_eq_zero' {V : Type*} [AddCommMonoid V] [Module K V] (a : V) : a + a = 0 := by
  rw [← two_smul K a, CharTwo.two_eq_zero (R := K), zero_smul]

omit [AddCommGroup M] [Module K M] in
/-- In characteristic two a vanishing sum has equal summands. -/
theorem eq_of_add_eq_zero' {V : Type*} [AddCommMonoid V] [Module K V] {a b : V}
    (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [add_self_eq_zero' (K := K) b, add_zero]
    _ = (a + b) + b := (add_assoc _ _ _).symm
    _ = b := by rw [h, zero_add]

/-- Linear maps obeying a co-Leibniz rule twisted by `φ` on the right and `φ'` on the left. -/
@[expose] def TwistedCoLeibniz (b φ φ' : ReducedTensorWords K M →ₗ[K] ReducedTensorWords K N) :
    Prop :=
  ∀ z, deconcatenation K N (b z) =
    TensorProduct.map b φ (deconcatenation K M z) + TensorProduct.map φ' b (deconcatenation K M z)

omit [CharP K 2] in
/-- Block induction: a twisted co-Leibniz map with no letter part on the blocks of a tuple
vanishes on all of them. -/
theorem subword_eq_zero_of_letter {b φ φ' : ReducedTensorWords K M →ₗ[K] ReducedTensorWords K N}
    (hb : TwistedCoLeibniz b φ φ') {n : ℕ} (y : Fin n → M)
    (hl : ∀ s len, letter K N (b (subword K y s len)) = 0) :
    ∀ len s, b (subword K y s len) = 0 := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro s
    apply eq_of_deconcatenation_eq_of_letter_eq K N
    · rw [hb, map_zero, deconcatenation_subword, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_Ioo] at hc
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, ih c hc.2 s,
        ih (len - c) (by omega) (s + c), TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        add_zero]
    · rw [hl, map_zero]

/-- The sum (= difference in characteristic two) of two coalgebra maps is twisted
co-Leibniz. -/
theorem twistedCoLeibniz_add {φ φ' : ReducedTensorWords K M →ₗ[K] ReducedTensorWords K N}
    (hφ : IsCoalgHom K φ) (hφ' : IsCoalgHom K φ') : TwistedCoLeibniz (φ + φ') φ φ' := by
  intro z
  rw [LinearMap.add_apply, map_add, hφ.deconcatenation_apply, hφ'.deconcatenation_apply]
  have h : TensorProduct.map φ φ + TensorProduct.map φ' φ' =
      TensorProduct.map (φ + φ') φ + TensorProduct.map φ' (φ + φ') := by
    apply TensorProduct.ext'
    intro a c
    simp only [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    have := add_self_eq_zero' (K := K) (φ' a ⊗ₜ[K] φ c)
    calc φ a ⊗ₜ[K] φ c + φ' a ⊗ₜ[K] φ' c
        = φ a ⊗ₜ[K] φ c + φ' a ⊗ₜ[K] φ' c + (φ' a ⊗ₜ[K] φ c + φ' a ⊗ₜ[K] φ c) := by
          rw [this, add_zero]
      _ = _ := by abel
  exact LinearMap.congr_fun h (deconcatenation K M z)

omit [CharP K 2] in
/-- The intertwining defect of a coalgebra map between two coderivations is twisted
co-Leibniz (characteristic two, so the defect is a sum). -/
theorem twistedCoLeibniz_intertwine {φ : ReducedTensorWords K M →ₗ[K] ReducedTensorWords K N}
    (hφ : IsCoalgHom K φ) {D : Module.End K (ReducedTensorWords K M)}
    {D' : Module.End K (ReducedTensorWords K N)} (hD : IsCoderivation K D)
    (hD' : IsCoderivation K D') : TwistedCoLeibniz (φ ∘ₗ D + D' ∘ₗ φ) φ φ := by
  intro z
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
    hφ.deconcatenation_apply, hD.deconcatenation_apply, hD'.deconcatenation_apply,
    hφ.deconcatenation_apply]
  have h₁ : TensorProduct.map φ φ ∘ₗ
      (LinearMap.rTensor (ReducedTensorWords K M) D + LinearMap.lTensor (ReducedTensorWords K M) D) =
      TensorProduct.map (φ ∘ₗ D) φ + TensorProduct.map φ (φ ∘ₗ D) := by
    apply TensorProduct.ext'
    intro a c
    simp [TensorProduct.map_tmul]
  have h₂ : (LinearMap.rTensor (ReducedTensorWords K N) D' +
      LinearMap.lTensor (ReducedTensorWords K N) D') ∘ₗ TensorProduct.map φ φ =
      TensorProduct.map (D' ∘ₗ φ) φ + TensorProduct.map φ (D' ∘ₗ φ) := by
    apply TensorProduct.ext'
    intro a c
    simp [TensorProduct.map_tmul]
  have e₁ := LinearMap.congr_fun h₁ (deconcatenation K M z)
  have e₂ := LinearMap.congr_fun h₂ (deconcatenation K M z)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at e₁ e₂
  rw [e₁, e₂]
  have h₃ : TensorProduct.map (φ ∘ₗ D + D' ∘ₗ φ) φ =
      TensorProduct.map (φ ∘ₗ D) φ + TensorProduct.map (D' ∘ₗ φ) φ := by
    apply TensorProduct.ext'
    intro a c
    simp [TensorProduct.map_tmul, TensorProduct.add_tmul]
  have h₄ : TensorProduct.map φ (φ ∘ₗ D + D' ∘ₗ φ) =
      TensorProduct.map φ (φ ∘ₗ D) + TensorProduct.map φ (D' ∘ₗ φ) := by
    apply TensorProduct.ext'
    intro a c
    simp [TensorProduct.map_tmul, TensorProduct.tmul_add]
  rw [h₃, h₄, LinearMap.add_apply, LinearMap.add_apply]
  abel

/-- The square of a coderivation is a coderivation in characteristic two. -/
theorem twistedCoLeibniz_square {D : Module.End K (ReducedTensorWords K M)}
    (hD : IsCoderivation K D) : TwistedCoLeibniz (D ∘ₗ D) LinearMap.id LinearMap.id := by
  intro z
  have h : (LinearMap.rTensor (ReducedTensorWords K M) D +
      LinearMap.lTensor (ReducedTensorWords K M) D) ∘ₗ
      (LinearMap.rTensor (ReducedTensorWords K M) D +
        LinearMap.lTensor (ReducedTensorWords K M) D) =
      TensorProduct.map (D ∘ₗ D) LinearMap.id + TensorProduct.map LinearMap.id (D ∘ₗ D) := by
    apply TensorProduct.ext'
    intro a c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, TensorProduct.map_tmul, LinearMap.id_apply]
    have := add_self_eq_zero' (K := K) (D a ⊗ₜ[K] D c)
    calc D (D a) ⊗ₜ[K] c + D a ⊗ₜ[K] D c + (D a ⊗ₜ[K] D c + a ⊗ₜ[K] D (D c))
        = D (D a) ⊗ₜ[K] c + a ⊗ₜ[K] D (D c) + (D a ⊗ₜ[K] D c + D a ⊗ₜ[K] D c) := by abel
      _ = _ := by rw [this, add_zero]
  have e := LinearMap.congr_fun h (deconcatenation K M z)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at e
  rw [LinearMap.comp_apply, hD.deconcatenation_apply, hD.deconcatenation_apply, ← e]

section Cuts

open FunctorComponents

/-- The word of the values of `τ` on the blocks of a decomposition. -/
@[expose] def cutWord (τ : ReducedTensorWords K M →ₗ[K] N) {n k : ℕ} (y : Fin n → M)
    (c : Cuts n (k + 1)) : ReducedTensorWords K N :=
  of K N ⟨k + 1, k.succ_pos⟩ (PiTensorProduct.tprod K fun i : Fin (k + 1) ↦
    τ (subword K y (c.1 i.castSucc) ((c.1 i.succ : ℕ) - c.1 i.castSucc)))

theorem cuts_val_lt {n k : ℕ} (c : Cuts n k) {i j : Fin (k + 1)} (h : i < j) :
    (c.1 i : ℕ) < c.1 j :=
  c.2.1 h

/-- The decomposition into the single block. -/
@[expose] def cutsOne (n : ℕ) (hn : 0 < n) : Cuts n 1 :=
  ⟨![0, Fin.last n], by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exact Fin.mk_lt_mk.mpr hn, rfl, rfl⟩

theorem cuts_one_eq {n : ℕ} (hn : 0 < n) (c : Cuts n 1) : c = cutsOne n hn := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact c.2.2.1
  · exact c.2.2.2

theorem cuts_zero_isEmpty {k : ℕ} (c : Cuts 0 (k + 1)) : False := by
  have h := c.2.1 (show (0 : Fin (k + 2)) < 1 from Fin.mk_lt_mk.mpr Nat.one_pos)
  have h0 := (c.1 0).isLt
  have h1 := (c.1 1).isLt
  rw [Fin.lt_def] at h
  omega

theorem cuts_first_pos {n k : ℕ} (c : Cuts n (k + 2)) : (0 : ℕ) < c.1 1 := by
  have := cuts_val_lt c (i := 0) (j := 1) (Fin.mk_lt_mk.mpr Nat.one_pos)
  rwa [c.2.2.1] at this

theorem cuts_first_le {n k : ℕ} (c : Cuts n (k + 2)) (i : Fin (k + 2)) :
    (c.1 1 : ℕ) ≤ c.1 i.succ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · exact le_rfl
  · exact le_of_lt (cuts_val_lt c (i := 1) (j := i'.succ.succ) (by
      rw [Fin.lt_def]; simp))

theorem cuts_first_lt {n k : ℕ} (c : Cuts n (k + 2)) : (c.1 1 : ℕ) < n := by
  have := cuts_val_lt c (i := 1) (j := Fin.last (k + 2)) (by rw [Fin.lt_def]; simp)
  rwa [c.2.2.2, Fin.val_last] at this

/-- The decomposition of the remaining word after the first block. -/
@[expose] def cutsTail {n k : ℕ} (c : Cuts n (k + 2)) : Cuts (n - c.1 1) (k + 1) :=
  ⟨fun i ↦ ⟨(c.1 i.succ : ℕ) - c.1 1, by have := (c.1 i.succ).isLt; omega⟩, by
    intro i j hij
    have := cuts_val_lt c (Fin.succ_lt_succ_iff.mpr hij)
    have := cuts_first_le c i
    rw [Fin.lt_def]
    simp only
    omega, by
    apply Fin.ext
    simp, by
    apply Fin.ext
    have h3 : (c.1 (Fin.last (k + 1)).succ : ℕ) = n := by
      rw [Fin.succ_last, c.2.2.2, Fin.val_last]
    simp only [Fin.val_last]
    omega⟩

/-- Prepend a first block of length `d` to a decomposition of the rest. -/
@[expose] def cutsCons {n k : ℕ} (d : ℕ) (hd : 0 < d) (hdn : d < n) (c : Cuts (n - d) (k + 1)) :
    Cuts n (k + 2) :=
  ⟨Fin.cons 0 (fun i ↦ ⟨d + c.1 i, by have := (c.1 i).isLt; omega⟩), by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · change (0 : Fin (n + 1)) < ⟨d + c.1 0, _⟩
      rw [Fin.lt_def]
      simp only [Fin.val_zero]
      omega
    · change (⟨d + c.1 i'.castSucc, _⟩ : Fin (n + 1)) < ⟨d + c.1 i'.succ, _⟩
      rw [Fin.lt_def]
      simp only
      have := cuts_val_lt c (Fin.castSucc_lt_succ (i := i'))
      omega, rfl, by
    apply Fin.ext
    change d + (c.1 (Fin.last (k + 1)) : ℕ) = n
    rw [c.2.2.2, Fin.val_last]
    omega⟩

theorem cutsCons_val_one {n k : ℕ} (d : ℕ) (hd : 0 < d) (hdn : d < n)
    (c : Cuts (n - d) (k + 1)) : ((cutsCons d hd hdn c).1 1 : ℕ) = d := by
  change d + (c.1 0 : ℕ) = d
  rw [c.2.2.1]
  rfl

theorem sigma_cuts_eq {n k : ℕ} {d₁ d₂ : {d : Fin n // 0 < d.val}} (h : d₁ = d₂)
    (c₁ : Cuts (n - d₁.1) k) (c₂ : Cuts (n - d₂.1) k) (hc : ∀ i, (c₁.1 i : ℕ) = c₂.1 i) :
    (⟨d₁, c₁⟩ : Σ d : {d : Fin n // 0 < d.val}, Cuts (n - d.1) k) = ⟨d₂, c₂⟩ := by
  subst h
  congr
  apply Subtype.ext
  funext i
  exact Fin.ext (hc i)

theorem cutsCons_tail {n k : ℕ} (c : Cuts n (k + 2)) :
    cutsCons (c.1 1) (cuts_first_pos c) (cuts_first_lt c) (cutsTail c) = c := by
  apply Subtype.ext
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
  · exact c.2.2.1.symm
  · apply Fin.ext
    simp only [cutsCons, cutsTail, Fin.cons_succ]
    have := cuts_first_le c i'
    omega

/-- Decompositions into at least two blocks are pairs of a first block and a decomposition of
the rest. -/
@[expose] def cutsSuccEquiv (n k : ℕ) :
    Cuts n (k + 2) ≃ Σ d : {d : Fin n // 0 < d.val}, Cuts (n - d.1) (k + 1) where
  toFun c := ⟨⟨⟨c.1 1, cuts_first_lt c⟩, cuts_first_pos c⟩, cutsTail c⟩
  invFun p := cutsCons p.1.1 p.1.2 p.1.1.isLt p.2
  left_inv c := cutsCons_tail c
  right_inv p := by
    obtain ⟨⟨d, hd⟩, c⟩ := p
    apply sigma_cuts_eq (Subtype.ext (Fin.ext (cutsCons_val_one d hd d.isLt c)))
    intro i
    simp only [cutsTail, cutsCons, Fin.cons_succ, Fin.cons_one]
    rw [c.2.2.1]
    simp

/-- The tuple after the first `d` letters. -/
@[expose] def dropTuple {n : ℕ} (y : Fin n → M) (d : ℕ) : Fin (n - d) → M :=
  fun j ↦ y ⟨d + j, by have := j.isLt; omega⟩

omit [CharP K 2] in
theorem cutWord_cutsCons (τ : ReducedTensorWords K M →ₗ[K] N) {n k : ℕ}
    (y : Fin n → M) (d : ℕ) (hd : 0 < d) (hdn : d < n) (c : Cuts (n - d) (k + 1)) :
    cutWord τ y (cutsCons d hd hdn c) =
      prepend K N (τ (subword K y 0 d)) (cutWord τ (dropTuple y d) c) := by
  rw [cutWord, cutWord, prepend_of_tprod]
  refine of_tprod_congr K N _ rfl fun i ↦ ?_
  rw [Fin.cast_eq_self]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp only [cutsCons, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one,
      Fin.val_zero]
    rw [c.2.2.1]
    simp
  · simp only [cutsCons, ← Fin.succ_castSucc, Fin.cons_succ]
    have h1 := (c.1 j.succ).isLt
    have h2 := cuts_val_lt c (Fin.castSucc_lt_succ (i := j))
    congr 1
    rw [show d + (c.1 j.succ : ℕ) - (d + c.1 j.castSucc) = c.1 j.succ - c.1 j.castSucc by omega]
    refine subword_congr K y (dropTuple y d) (a := d + c.1 j.castSucc) (a' := c.1 j.castSucc)
      (by omega) (by omega) fun i hi ↦ ?_
    exact congrArg y (Fin.ext (by simp only; omega))

omit [CharP K 2] in
/-- The Taylor expansion of a block, summed over decompositions with fewer than `L` cuts. -/
theorem coalgHom_subword_eq_sum_cuts_range (τ : ReducedTensorWords K M →ₗ[K] N) :
    ∀ (n : ℕ) (y : Fin n → M) (L : ℕ), n ≤ L →
      coalgHom K τ (subword K y 0 n) =
        ∑ k ∈ Finset.range L, ∑ c : Cuts n (k + 1), cutWord τ y c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y L hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [subword_length_zero, map_zero]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ (cuts_zero_isEmpty c).elim
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [coalgHom_subword, Finset.sum_range_succ', add_comm]
  congr 1
  swap
  · rw [Fintype.sum_eq_single (cutsOne n hn) (fun c hc ↦ (hc (cuts_one_eq hn c)).elim),
      cutWord, ofLetter_eq_of_tprod]
    refine of_tprod_congr K N _ rfl fun i ↦ ?_
    fin_cases i
    simp [cutsOne]
  · symm
    calc ∑ k ∈ Finset.range L', ∑ c : Cuts n (k + 2), cutWord τ y c
        = ∑ k ∈ Finset.range L', ∑ d : {d : Fin n // 0 < d.val}, ∑ c : Cuts (n - d.1) (k + 1),
            prepend K N (τ (subword K y 0 d.1)) (cutWord τ (dropTuple y d.1) c) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← (cutsSuccEquiv n k).symm.sum_comp, Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          exact cutWord_cutsCons τ y d.1 d.2 d.1.isLt c
      _ = ∑ d : {d : Fin n // 0 < d.val}, prepend K N (τ (subword K y 0 d.1))
            (∑ k ∈ Finset.range L', ∑ c : Cuts (n - d.1) (k + 1),
              cutWord τ (dropTuple y d.1) c) := by
          rw [Finset.sum_comm]
          simp only [map_sum]
      _ = ∑ d : {d : Fin n // 0 < d.val}, prepend K N (τ (subword K y 0 d.1))
            (coalgHom K τ (subword K y (0 + d.1) (n - d.1))) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have := d.1.isLt
          have := d.2
          rw [← ih (n - d.1) (by omega) _ L' (by omega)]
          congr 2
          refine subword_congr K (dropTuple y d.1) y (by omega) (by omega) fun i hi ↦ ?_
          exact congrArg y (Fin.ext (by simp only; omega))
      _ = ∑ d ∈ Finset.range n, prepend K N (τ (subword K y 0 d))
            (coalgHom K τ (subword K y (0 + d) (n - d))) := by
          rw [Finset.sum_range, ← Fintype.sum_subtype_add_sum_subtype (fun d : Fin n ↦ 0 < d.val)]
          have hz : ∑ d : {d : Fin n // ¬ 0 < d.val}, prepend K N (τ (subword K y 0 d.1.val))
              (coalgHom K τ (subword K y (0 + d.1.val) (n - d.1.val))) = 0 := by
            refine Finset.sum_eq_zero fun d _ ↦ ?_
            have h0 : d.1.val = 0 := by have := d.2; omega
            rw [h0, subword_length_zero, map_zero, map_zero, LinearMap.zero_apply]
          rw [hz, add_zero]

omit [CharP K 2] in
/-- The Taylor expansion `coalgHom τ` of a word is the sum of the words of block values over
all decompositions into consecutive nonempty blocks. -/
theorem coalgHom_subword_eq_sum_cuts (τ : ReducedTensorWords K M →ₗ[K] N) {n : ℕ}
    (y : Fin n → M) :
    coalgHom K τ (subword K y 0 n) = ∑ k : Fin n, ∑ c : Cuts n (k.1 + 1), cutWord τ y c := by
  rw [coalgHom_subword_eq_sum_cuts_range τ n y n le_rfl,
    Finset.sum_range fun k ↦ ∑ c : Cuts n (k + 1), cutWord τ y c]

end Cuts

end JainFirst.Unconditional.Marked.Strict
