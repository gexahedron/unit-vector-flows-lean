module

public import JainFirst.CurvedAInfinity
public import JainFirst.HochschildBarCoderivation
-- The block insertion maps of the Stasheff identities are evaluated on tuples.
import all JainFirst.CurvedAInfinity
-- The coderivation predicate of the bar presentation.
import all JainFirst.ParityHochschild

/-!
# The bar differential of parity A∞ operations

A family of multilinear operations `μₙ : A^{⊗ n} → A`, `n ≥ 0`, assembles to the linear map
`F : T → A` on the coaugmented tensor coalgebra, and its Taylor expansion `b = coderiv F` is a
coderivation. In characteristic two `b ∘ b` is again a coderivation, so it vanishes exactly
when its letter component `F ∘ b` vanishes. On a word `x₁ ⋯ xₙ` this letter component is the
complete Stasheff sum over all blocks, empty blocks included. Thus `b² = 0` if and only if the
curved Stasheff identities hold.

For a curved parity A∞ category, the operations on constant paths at an object `X` form such a
family on `Hom(X, X)`. Its Stasheff sum is the projection of the categorical Stasheff
expression on constant paths. Hence the bar differential of every endomorphism algebra of a
curved A∞ category squares to zero. For operations on an arbitrary quiver, the square of the
endomorphism bar differential vanishes exactly when the constant-path Stasheff identities hold.
-/

public noncomputable section

open TauCeti
open scoped TensorProduct BigOperators

namespace JainFirst.HochschildBar

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

section CharTwo

variable [CharP K 2]

private theorem double_eq_zero {M : Type*} [AddCommGroup M] [Module K M] (x : M) :
    x + x = 0 := by
  rw [← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]

/-- In characteristic two the square of a coderivation is a coderivation. -/
theorem isCoderivation_comp_self {f : Module.End K (TensorWords K A)}
    (hf : ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f) :
    ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) (f ∘ₗ f) := by
  unfold ParityHochschild.IsCoderivation at *
  rw [← LinearMap.comp_assoc, hf, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]
  congr 1
  apply TensorProduct.ext'
  intro u v
  simp only [ParityHochschild.onTensor, LinearMap.comp_apply, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add]
  calc
    _ = f (f u) ⊗ₜ[K] v + u ⊗ₜ[K] f (f v) + (f u ⊗ₜ[K] f v + f u ⊗ₜ[K] f v) := by abel
    _ = _ := by rw [double_eq_zero (K := K) (f u ⊗ₜ[K] f v), add_zero]

/-- **Square-zero criterion.** In characteristic two the Taylor expansion of `F` squares to
zero exactly when `F` vanishes after it. -/
theorem coderiv_comp_self_eq_zero_iff (F : TensorWords K A →ₗ[K] A) :
    coderiv F ∘ₗ coderiv F = 0 ↔ F ∘ₗ coderiv F = 0 := by
  constructor
  · intro h
    calc F ∘ₗ coderiv F = (wordLetter ∘ₗ coderiv F) ∘ₗ coderiv F := by
          rw [wordLetter_comp_coderiv]
      _ = wordLetter ∘ₗ (coderiv F ∘ₗ coderiv F) := LinearMap.comp_assoc _ _ _
      _ = 0 := by rw [h, LinearMap.comp_zero]
  · intro h
    refine eq_zero_of_wordLetter_comp_eq_zero
      (isCoderivation_comp_self (isCoderivation_coderiv F)) ?_
    rw [← LinearMap.comp_assoc, wordLetter_comp_coderiv, h]

end CharTwo

/-! ### Operations and their Taylor map -/

/-- The linear map on tensor words that applies the operation of each arity. -/
def taylorMap (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) : TensorWords K A →ₗ[K] A :=
  DirectSum.toModule K ℕ A fun n ↦ PiTensorProduct.lift (μ n)

@[simp]
theorem taylorMap_of_tprod (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) (n : ℕ) (x : Fin n → A) :
    taylorMap μ (TensorWords.of K A n (PiTensorProduct.tprod K x)) = μ n x := by
  rw [taylorMap, TensorWords.of_def, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]

/-- The bar differential of a family of operations: the Taylor expansion of its Taylor map. -/
def barDifferential (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) : Module.End K (TensorWords K A) :=
  coderiv (taylorMap μ)

theorem barDifferential_eq (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) :
    barDifferential μ = coderiv (taylorMap μ) := by
  rfl

theorem isCoderivation_barDifferential (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) :
    ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) (barDifferential μ) :=
  isCoderivation_coderiv _

/-- The arity-`n` operation is the letter component of the bar differential on words of
length `n`. -/
theorem wordLetter_barDifferential (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) (n : ℕ)
    (x : Fin n → A) :
    wordLetter (barDifferential μ (TensorWords.of K A n (PiTensorProduct.tprod K x))) =
      μ n x := by
  rw [barDifferential, wordLetter_coderiv, taylorMap_of_tprod]

/-- On the empty word the bar differential is the curvature letter. -/
theorem barDifferential_one (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) :
    barDifferential μ 1 = letterWord (μ 0 fun i ↦ i.elim0) := by
  have h0 : (1 : TensorWords K A) =
      TensorWords.subword K (fun i : Fin 0 ↦ (i.elim0 : A)) 0 0 :=
    (TensorWords.subword_length_zero K _ le_rfl).symm
  rw [barDifferential, h0, coderiv_subword]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
  rw [TensorWords.subword_length_zero K _ le_rfl, wordConcat_tmul, one_mul, mul_one,
    TensorWords.one_eq_of_zero, taylorMap_of_tprod]

/-- The complete quadratic Stasheff expression of a family of operations on a tuple, summed
over all blocks, including empty blocks at the `n + 1` positions. -/
def stasheffSum (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) {n : ℕ} (x : Fin n → A) : A :=
  ∑ b : AInfinityBlock n, μ b.outerArity (b.replaceInputs x (μ b.length (b.innerInputs x)))

private theorem apply_congr_length (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) {k k' : ℕ}
    (h : k = k') (t : Fin k → A) (t' : Fin k' → A)
    (ht : ∀ (i : ℕ) (hi : i < k), t ⟨i, hi⟩ = t' ⟨i, h ▸ hi⟩) : μ k t = μ k' t' := by
  subst h
  congr 1
  funext i
  exact ht i i.isLt

omit [AddCommGroup A] [Module K A] in
private theorem append_three_apply {l k : ℕ} (u : Fin l → A) (f : A) (v : Fin k → A) (i : ℕ)
    (hi : i < l + 1 + k) :
    Fin.append (Fin.append u fun _ : Fin 1 ↦ f) v ⟨i, hi⟩ =
      if h : i < l then u ⟨i, h⟩ else if h' : i = l then f else v ⟨i - (l + 1), by omega⟩ := by
  rcases lt_trichotomy i l with h | rfl | h
  · rw [dite_eq_left h, show (⟨i, hi⟩ : Fin (l + 1 + k)) = Fin.castAdd k (Fin.castAdd 1 ⟨i, h⟩) from
      rfl, Fin.append_left, Fin.append_left]
  · rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl,
      show (⟨i, hi⟩ : Fin (i + 1 + k)) = Fin.castAdd k (Fin.natAdd i (0 : Fin 1)) from rfl,
      Fin.append_left, Fin.append_right]
  · rw [dite_eq_right (by omega), dite_eq_right (by omega),
      show (⟨i, hi⟩ : Fin (l + 1 + k)) = Fin.natAdd (l + 1) ⟨i - (l + 1), by omega⟩ from
        Fin.ext (by simp; omega), Fin.append_right]

/-- The summand of the Taylor expansion collapsing the block of length `s` at position `p` is
the insertion term of that block. -/
private theorem taylorMap_wordConcat_block (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) {n : ℕ}
    (x : Fin n → A) (b : AInfinityBlock n) :
    taylorMap μ (wordConcat ((TensorWords.subword K x 0 b.start ⊗ₜ taylorMap μ
        (TensorWords.subword K x b.start (b.start + b.length - b.start))) ⊗ₜ
          TensorWords.subword K x (b.start + b.length) (n - (b.start + b.length)))) =
      μ b.outerArity (b.replaceInputs x (μ b.length (b.innerInputs x))) := by
  have har := b.arity
  rw [Nat.add_sub_cancel_left, TensorWords.subword_eq_of_tprod K x (by omega),
    TensorWords.subword_eq_of_tprod K x (by omega),
    TensorWords.subword_eq_of_tprod K x (by omega), taylorMap_of_tprod, wordConcat_of_tprod,
    taylorMap_of_tprod]
  have hlen : b.start + 1 + (n - (b.start + b.length)) = b.outerArity := by
    simp only [AInfinityBlock.outerArity, AInfinityBlock.tail]
    omega
  refine apply_congr_length μ hlen _ _ fun i hi ↦ ?_
  rw [append_three_apply]
  unfold AInfinityBlock.replaceInputs AInfinityBlock.innerInputs
  simp only
  split_ifs with h₁ h₂
  · exact congrArg x (Fin.ext (by simp))
  · rfl
  · exact congrArg x (Fin.ext (by simp only; omega))

private theorem sum_triangle_blocks {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → ℕ → M) :
    ∑ c ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (c + 1), g e (c - e) =
      ∑ b : AInfinityBlock n, g b.start b.length := by
  have hR : (∑ b : AInfinityBlock n, g b.start b.length) =
      ∑ s ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n - s + 1), g p s := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Fin.sum_univ_eq_sum_range (fun p ↦ g p s) _
  have h4 : ∀ m ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (m + 1), g k (m - k)) =
      ∑ k ∈ Finset.range (m + 1), g (m - k) k := by
    intro m _
    rw [← Finset.sum_range_reflect (fun j ↦ g (m - j) j) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range] at hk
    congr 1; omega
  rw [hR, Finset.sum_congr rfl h4, Finset.sum_range_diag_flip (n + 1) (fun a b ↦ g b a)]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_range] at hs
  rw [show n + 1 - s = n - s + 1 by omega]

/-- **The letter component of `b ∘ b`.** On a word, the Taylor map after the bar differential
is the complete Stasheff sum. -/
theorem taylorMap_barDifferential (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) (n : ℕ)
    (x : Fin n → A) :
    taylorMap μ (barDifferential μ (TensorWords.of K A n (PiTensorProduct.tprod K x))) =
      stasheffSum μ x := by
  rw [barDifferential, TensorWords.of_tprod_eq_subword, coderiv_subword, map_sum]
  simp_rw [map_sum, Nat.zero_add]
  set g : ℕ → ℕ → A := fun p s ↦ taylorMap μ (wordConcat ((TensorWords.subword K x 0 p ⊗ₜ
    taylorMap μ (TensorWords.subword K x p (p + s - p))) ⊗ₜ
      TensorWords.subword K x (p + s) (n - (p + s)))) with hg
  have h : ∀ c ∈ Finset.range (n + 1), ∀ e ∈ Finset.range (c + 1),
      taylorMap μ (wordConcat ((TensorWords.subword K x 0 e ⊗ₜ
        taylorMap μ (TensorWords.subword K x e (c - e))) ⊗ₜ TensorWords.subword K x c (n - c))) =
      g e (c - e) := by
    intro c _ e he
    simp only [Finset.mem_range] at he
    rw [hg]
    dsimp only
    rw [show e + (c - e) = c by omega]
  rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl (h c hc), sum_triangle_blocks n g,
    stasheffSum]
  exact Finset.sum_congr rfl fun b _ ↦ taylorMap_wordConcat_block μ x b

section CharTwo

variable [CharP K 2]

/-- **Square-zero bar differential.** In characteristic two the bar differential of a family of
operations squares to zero exactly when the complete Stasheff sum vanishes on every tuple. -/
theorem barDifferential_sq_eq_zero_iff (μ : ∀ n : ℕ, (Fin n → A) →ₘₗ[K] A) :
    barDifferential μ ∘ₗ barDifferential μ = 0 ↔
      ∀ (n : ℕ) (x : Fin n → A), stasheffSum μ x = 0 := by
  rw [barDifferential, coderiv_comp_self_eq_zero_iff]
  constructor
  · intro h n x
    rw [← taylorMap_barDifferential, barDifferential, ← LinearMap.comp_apply, h,
      LinearMap.zero_apply]
  · intro h
    refine TensorWords.linearMap_ext K A fun n x ↦ ?_
    rw [LinearMap.comp_apply, ← barDifferential, taylorMap_barDifferential, h,
      LinearMap.zero_apply]

end CharTwo

/-! ### Constant paths of a parity A∞ category -/

omit [AddCommGroup A] [Module K A] in
private theorem replaceInputs_comp {M N : Type*} {n : ℕ} (b : AInfinityBlock n) (g : M → N)
    (x : Fin n → M) (z : M) :
    b.replaceInputs (fun i ↦ g (x i)) (g z) = fun i ↦ g (b.replaceInputs x z i) := by
  funext i
  unfold AInfinityBlock.replaceInputs
  split_ifs <;> rfl

section Category

universe u v w

variable {R : Type w} [CommRing R] {O : Type u} {Q : ParityLinearQuiver.{u, v, w} R O}

/-- The operations on constant paths at an object, a family of operations on its
endomorphism module. -/
def endOperations (m : Q.Operations) (X : O) : ∀ n : ℕ, (Fin n → Q.hom X X) →ₘₗ[R] Q.hom X X :=
  fun n ↦ m n fun _ ↦ X

theorem endOperations_apply (m : Q.Operations) (X : O) (n : ℕ) (x : Fin n → Q.hom X X) :
    endOperations m X n x = m n (fun _ ↦ X) x := by
  rfl

/-- On a constant path the categorical Stasheff expression is the included Stasheff sum of
the endomorphism operations. -/
theorem stasheff_const (m : Q.Operations) (X : O) {n : ℕ} (x : Fin n → Q.hom X X) :
    m.stasheff (fun _ : Fin (n + 1) ↦ X) x = Q.ι X X (stasheffSum (endOperations m X) x) := by
  rw [ParityLinearQuiver.Operations.stasheff_apply, stasheffSum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ParityLinearQuiver.Operations.insertion_apply]
  have hin : b.innerPath (fun _ : Fin (n + 1) ↦ X) = fun _ ↦ X := rfl
  have hout : b.outerPath (fun _ : Fin (n + 1) ↦ X) = fun _ ↦ X := rfl
  rw [hin, hout, ParityLinearQuiver.Operations.extend_apply]
  have hinner : b.innerInputs (fun i ↦ Q.ι X X (x i)) =
      fun i ↦ Q.ι X X (b.innerInputs x i) := rfl
  rw [hinner, ParityLinearQuiver.Operations.extend_apply]
  simp only [ParityLinearQuiver.π_ι]
  rw [replaceInputs_comp b (Q.ι X X)]
  simp only [ParityLinearQuiver.π_ι]
  rfl

variable [CharP R 2]

/-- **Bar differential of an endomorphism algebra.** For arbitrary operations on a parity
quiver, the bar differential of the endomorphism operations at `X` squares to zero exactly when
the Stasheff identities hold on all constant paths at `X`. -/
theorem barDifferential_endOperations_sq_eq_zero_iff (m : Q.Operations) (X : O) :
    barDifferential (endOperations m X) ∘ₗ barDifferential (endOperations m X) = 0 ↔
      ∀ (n : ℕ) (x : Fin n → Q.hom X X), m.stasheff (fun _ : Fin (n + 1) ↦ X) x = 0 := by
  rw [barDifferential_sq_eq_zero_iff]
  refine forall_congr' fun n ↦ forall_congr' fun x ↦ ?_
  rw [stasheff_const, ← map_zero (Q.ι X X), (Q.inclusion_injective X X).eq_iff]

/-- For a parity quiver with at most one object, the Stasheff identities in every arity are
equivalent to the vanishing of the squares of the bar differentials. -/
theorem stasheff_iff_barDifferential_sq_of_subsingleton [Subsingleton O] (m : Q.Operations) :
    (∀ (n : ℕ) (Y : Fin (n + 1) → O), m.stasheff Y = 0) ↔
      ∀ X : O, barDifferential (endOperations m X) ∘ₗ barDifferential (endOperations m X) = 0 := by
  simp only [barDifferential_endOperations_sq_eq_zero_iff]
  constructor
  · intro h X n x
    rw [h n]
    rfl
  · intro h n Y
    have hY : Y = fun _ ↦ Y 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hY]
    exact MultilinearMap.ext (h (Y 0) n)

/-- **The bar differential of a curved parity A∞ category.** At every object the endomorphism
bar differential, including its curvature term, squares to zero. -/
theorem _root_.JainFirst.CurvedAInfinityCategory.barDifferential_sq
    (C : CurvedAInfinityCategory Q) (X : O) :
    barDifferential (endOperations C.m X) ∘ₗ barDifferential (endOperations C.m X) = 0 :=
  (barDifferential_endOperations_sq_eq_zero_iff C.m X).mpr fun n x ↦ by
    rw [C.stasheff n]
    rfl

omit [CharP R 2] in
/-- The nullary endomorphism operation is the curvature. -/
theorem endOperations_zero (m : Q.Operations) (X : O) :
    endOperations m X 0 (fun i ↦ i.elim0) = m.curvature X := by
  apply Q.inclusion_injective X X
  have hY : (![X] : Fin 1 → O) = fun _ ↦ X := funext fun i ↦ by fin_cases i; rfl
  have h := m.extend_zero X
  rw [hY, ParityLinearQuiver.Operations.extend_apply] at h
  rw [← h]
  congr 2
  funext i
  exact i.elim0

omit [CharP R 2] in
/-- The unary endomorphism operation is the differential. -/
theorem endOperations_one (m : Q.Operations) (X : O) (f : Q.hom X X) :
    endOperations m X 1 (fun _ ↦ f) = m.differential X X f := by
  apply Q.inclusion_injective X X
  have hY : (![X, X] : Fin 2 → O) = fun _ ↦ X := funext fun i ↦ by fin_cases i <;> rfl
  have h := m.extend_one X X f
  rw [hY, ParityLinearQuiver.Operations.extend_apply] at h
  rw [← h]
  congr 2
  funext i
  fin_cases i
  simp

omit [CharP R 2] in
/-- On the empty word the endomorphism bar differential is the curvature letter. -/
theorem barDifferential_endOperations_one (m : Q.Operations) (X : O) :
    barDifferential (endOperations m X) 1 = letterWord (m.curvature X) := by
  rw [barDifferential_one, endOperations_zero]

omit [CharP R 2] in
/-- The letter component in arity one is the unary operation of the category. -/
theorem wordLetter_barDifferential_letterWord (m : Q.Operations) (X : O) (f : Q.hom X X) :
    wordLetter (barDifferential (endOperations m X) (letterWord f)) = m.differential X X f := by
  rw [letterWord_apply', wordLetter_barDifferential, endOperations_one]

end Category

end JainFirst.HochschildBar
