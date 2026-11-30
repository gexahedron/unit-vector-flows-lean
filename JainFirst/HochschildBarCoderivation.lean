module

public import JainFirst.ParityHochschild
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation
-- The coderivation predicate, letter maps, and empty-word lemma of the bar presentation.
import all JainFirst.ParityHochschild

/-!
# Curved coderivations of the coaugmented bar coalgebra

Let `T` be the coaugmented tensor coalgebra on a module `A`, with deconcatenation. Every linear
map `F : T → A`, including its value on the empty word, has a Taylor expansion `coderiv F`. It
cuts a word in three consecutive pieces and replaces the middle piece by the letter `F` of it.
The middle piece may be empty, so the value of `F` on the empty word is inserted at every
position. This is the curved bar differential when `F` collects the operations `mₙ`.

We prove the unsigned co-Leibniz rule for `coderiv F`, that its letter component is `F`, and
that every coderivation is the Taylor expansion of its letter component. Hence coderivations
of `T` correspond to linear maps `T → A`, with no positivity condition on arity. In
characteristic two the co-Leibniz rule has no signs, so these coderivations are the parity
Hochschild cochains of `JainFirst.ParityHochschild`.

The determinedness argument reduces to the reduced coalgebra after showing that a coderivation
with vanishing letter component annihilates the empty word.
-/

public noncomputable section

open TauCeti
open scoped TensorProduct BigOperators

namespace JainFirst.HochschildBar

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- A sum over an initial range, extended by zero to a longer range. -/
theorem sum_range_eq_sum_ite {m n : ℕ} (h : m ≤ n) (g : ℕ → M) :
    ∑ c ∈ Finset.range (m + 1), g c =
      ∑ c ∈ Finset.range (n + 1), if c ≤ m then g c else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun c ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

/-- A sum over a shifted range, written over the full range with a lower bound. -/
theorem sum_range_shift (a m : ℕ) (g : ℕ → M) :
    ∑ j ∈ Finset.range (m + 1), g (a + j) =
      ∑ k ∈ Finset.range (a + m + 1), if a ≤ k then g k else 0 := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ k ∈ Finset.Ico (0 + a) (m + 1 + a), g k := by
      rw [← Finset.sum_Ico_add', Nat.Ico_zero_eq_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
    _ = _ := by
      refine Finset.sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_Ico, Finset.mem_range, Finset.mem_filter]
      omega

private theorem sum_ite_le (p : Prop) [Decidable p] (s : Finset ℕ) (g : ℕ → M) :
    (∑ e ∈ s, if p then g e else 0) = if p then ∑ e ∈ s, g e else 0 := by
  split_ifs <;> simp

/-- Reindexing a cut placed to the right of a collapsed block. -/
theorem sum_triangle_right (n : ℕ) (g : ℕ → ℕ → ℕ → M) :
    ∑ c ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (c + 1),
        ∑ j ∈ Finset.range (n - c + 1), g e c (c + j) =
      ∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (k + 1),
        ∑ e ∈ Finset.range (c + 1), g e c k := by
  have hL : ∀ c ∈ Finset.range (n + 1), (∑ e ∈ Finset.range (c + 1),
      ∑ j ∈ Finset.range (n - c + 1), g e c (c + j)) =
      ∑ k ∈ Finset.range (n + 1), if c ≤ k then ∑ e ∈ Finset.range (c + 1), g e c k else 0 := by
    intro c hc
    simp only [Finset.mem_range] at hc
    have hn : c + (n - c) = n := by omega
    simp_rw [sum_range_shift c (n - c), hn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact sum_ite_le _ _ _
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range] at hk
  exact (sum_range_eq_sum_ite (by omega) _).symm

/-- Reindexing a cut placed to the left of a collapsed block. -/
theorem sum_triangle_left (n : ℕ) (h : ℕ → ℕ → ℕ → M) :
    ∑ c ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (c + 1),
        ∑ i ∈ Finset.range (e + 1), h i e c =
      ∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - k + 1),
        ∑ e ∈ Finset.range (c + 1), h k (k + e) (k + c) := by
  -- Both sides are the sum over `k ≤ e ≤ c ≤ n` with `k` outermost.
  set Ψ : ℕ → ℕ → M := fun k c ↦
    ∑ e ∈ Finset.range (c + 1), if k ≤ e then h k e c else 0 with hΨ
  have hL : ∀ c ∈ Finset.range (n + 1), (∑ e ∈ Finset.range (c + 1),
      ∑ i ∈ Finset.range (e + 1), h i e c) = ∑ k ∈ Finset.range (n + 1), Ψ k c := by
    intro c hc
    simp only [Finset.mem_range] at hc
    rw [hΨ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [Finset.mem_range] at he
    exact sum_range_eq_sum_ite (by omega) _
  have hR : ∀ k ∈ Finset.range (n + 1), (∑ c ∈ Finset.range (n - k + 1),
      ∑ e ∈ Finset.range (c + 1), h k (k + e) (k + c)) =
      ∑ c ∈ Finset.range (n + 1), Ψ k c := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hΨ' : ∀ c, (∑ e ∈ Finset.range (c + 1), h k (k + e) (k + c)) = Ψ k (k + c) := by
      intro c
      rw [hΨ]
      exact sum_range_shift k c (fun e ↦ h k e (k + c))
    simp_rw [hΨ']
    rw [sum_range_shift k (n - k) (Ψ k), show k + (n - k) = n by omega]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hkc
    · rfl
    · rw [hΨ]
      exact (Finset.sum_eq_zero fun e he ↦ by
        simp only [Finset.mem_range] at he
        rw [ite_eq_right (by omega)]).symm
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]

end Sums

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]

/-- A single letter as a word of length one. -/
def letterWord : A →ₗ[K] TensorWords K A :=
  TensorWords.reducedInclusion K A ∘ₗ ReducedTensorWords.ofLetter K A

/-- The letter component of a tensor word. -/
def wordLetter : TensorWords K A →ₗ[K] A :=
  ReducedTensorWords.letter K A ∘ₗ TensorWords.reducedProjection K A

theorem letterWord_apply' (a : A) :
    letterWord (K := K) a = TensorWords.of K A 1 (PiTensorProduct.tprod K fun _ ↦ a) := by
  rw [letterWord, LinearMap.comp_apply, ReducedTensorWords.ofLetter_eq_of_tprod]
  exact TensorWords.reducedInclusion_of (R := K) (M := A) 1 _

/-- The letter maps of this file are those of `JainFirst.ParityHochschild`. -/
private theorem wordLetter_eq :
    (wordLetter : TensorWords K A →ₗ[K] A) = JainFirst.ParityHochschild.letterOut :=
  rfl

private theorem letterWord_eq :
    (letterWord : A →ₗ[K] TensorWords K A) = JainFirst.ParityHochschild.letterIn :=
  rfl

@[simp]
theorem wordLetter_letterWord (a : A) : wordLetter (letterWord (K := K) a) = a := by
  simp [wordLetter, letterWord]

/-- Concatenation of two words around a letter, `(w ⊗ f) ⊗ v ↦ w f v`. -/
def wordConcat : (TensorWords K A ⊗[K] A) ⊗[K] TensorWords K A →ₗ[K] TensorWords K A :=
  LinearMap.mul' K (TensorWords K A) ∘ₗ
    TensorProduct.map (LinearMap.mul' K (TensorWords K A) ∘ₗ
      TensorProduct.map LinearMap.id letterWord) LinearMap.id

theorem wordConcat_tmul (w : TensorWords K A) (f : A) (v : TensorWords K A) :
    wordConcat ((w ⊗ₜ f) ⊗ₜ v) = w * letterWord f * v := by
  simp [wordConcat]

/-- Concatenation of pure words around a letter appends the letter tuples. -/
theorem wordConcat_of_tprod {l k : ℕ} (w : Fin l → A) (f : A) (v : Fin k → A) :
    wordConcat ((TensorWords.of K A l (PiTensorProduct.tprod K w) ⊗ₜ f) ⊗ₜ
        TensorWords.of K A k (PiTensorProduct.tprod K v)) =
      TensorWords.of K A (l + 1 + k)
        (PiTensorProduct.tprod K (Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v)) := by
  rw [wordConcat_tmul, letterWord_apply', TensorWords.of_tprod_mul_of_tprod,
    TensorWords.of_tprod_mul_of_tprod]

/-- Concatenating two consecutive blocks of a tuple around the letter between them gives the
block that contains all three. -/
theorem wordConcat_subword {N : ℕ} (y : Fin N → A) {a j k p q : ℕ} (hp : p < N)
    (hpa : p = a + j) (hq : q = a + j + 1) (h : a + j + 1 + k ≤ N) :
    wordConcat ((TensorWords.subword K y a j ⊗ₜ y ⟨p, hp⟩) ⊗ₜ
        TensorWords.subword K y q k) =
      TensorWords.subword K y a (j + 1 + k) := by
  subst hpa hq
  rw [TensorWords.subword_eq_of_tprod K y (show a + j ≤ N by omega),
    TensorWords.subword_eq_of_tprod K y h,
    TensorWords.subword_eq_of_tprod K y (show a + (j + 1 + k) ≤ N by omega), wordConcat_of_tprod]
  refine TensorWords.of_tprod_congr K A fun t ↦ ?_
  induction t using Fin.addCases with
  | left t =>
    rw [Fin.append_left]
    induction t using Fin.addCases with
    | left t => rw [Fin.append_left]; rfl
    | right t =>
      rw [Fin.append_right]
      exact congrArg y (Fin.ext (by simp))
  | right t =>
    rw [Fin.append_right]
    exact congrArg y (Fin.ext (by simp; omega))

/-- The counit of a block, in terms of its length. -/
theorem counit_subword {n : ℕ} (x : Fin n → A) {a b : ℕ} (hab : a + b ≤ n) :
    TensorWords.counit K A (TensorWords.subword K x a b) = if b = 0 then 1 else 0 := by
  split_ifs with hb
  · subst hb
    rw [TensorWords.subword_length_zero K x (by omega), TensorWords.counit_one]
  · exact TensorWords.counit_subword_of_pos K x (Nat.pos_of_ne_zero hb)

/-! ### Leibniz rule for concatenation -/

/-- Cut the left word, keeping the letter and the right word with the second half. -/
def cutLeft :
    (TensorWords K A ⊗[K] A) ⊗[K] TensorWords K A →ₗ[K]
      TensorWords K A ⊗[K] ((TensorWords K A ⊗[K] A) ⊗[K] TensorWords K A) :=
  (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
    LinearMap.rTensor _ (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ
      LinearMap.rTensor _ (LinearMap.rTensor A (TensorWords.deconcatenation K A))

/-- Cut the right word, keeping the left word and the letter with the first half. -/
def cutRight :
    (TensorWords K A ⊗[K] A) ⊗[K] TensorWords K A →ₗ[K]
      ((TensorWords K A ⊗[K] A) ⊗[K] TensorWords K A) ⊗[K] TensorWords K A :=
  (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
    LinearMap.lTensor _ (TensorWords.deconcatenation K A)

private theorem cutLeft_tmul (w : TensorWords K A) (f : A) (v : TensorWords K A) :
    LinearMap.lTensor (TensorWords K A) wordConcat (cutLeft ((w ⊗ₜ f) ⊗ₜ v)) =
      LinearMap.lTensor (TensorWords K A)
        (wordConcat ∘ₗ (TensorProduct.mk K _ _).flip v ∘ₗ (TensorProduct.mk K _ _).flip f)
        (TensorWords.deconcatenation K A w) := by
  simp only [cutLeft, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  induction TensorWords.deconcatenation K A w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]

private theorem cutRight_tmul (w : TensorWords K A) (f : A) (v : TensorWords K A) :
    LinearMap.rTensor (TensorWords K A) wordConcat (cutRight ((w ⊗ₜ f) ⊗ₜ v)) =
      LinearMap.rTensor (TensorWords K A)
        (wordConcat ∘ₗ TensorProduct.mk K _ _ (w ⊗ₜ f))
        (TensorWords.deconcatenation K A v) := by
  simp only [cutRight, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
  induction TensorWords.deconcatenation K A v using TensorProduct.inductionOn with
  | tmul a b => simp
  | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]

private theorem subword_append_left {l k : ℕ} (w : Fin l → A) (f : A) (v : Fin k → A)
    {a b : ℕ} (hab : a + b ≤ l) :
    TensorWords.subword K w a b =
      TensorWords.subword K (Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v) a b := by
  refine TensorWords.subword_congr K _ _ hab (by omega) fun j hj ↦ ?_
  have h1 : (⟨a + j, by omega⟩ : Fin (l + 1 + k)) =
      Fin.castAdd k (Fin.castAdd 1 (⟨a + j, by omega⟩ : Fin l)) := Fin.ext rfl
  rw [h1, Fin.append_left, Fin.append_left]

private theorem subword_append_right {l k : ℕ} (w : Fin l → A) (f : A) (v : Fin k → A)
    {a b : ℕ} (hab : a + b ≤ k) :
    TensorWords.subword K v a b =
      TensorWords.subword K (Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v) (l + 1 + a) b := by
  refine TensorWords.subword_congr K _ _ hab (by omega) fun j hj ↦ ?_
  have h1 : (⟨l + 1 + a + j, by omega⟩ : Fin (l + 1 + k)) =
      Fin.natAdd (l + 1) (⟨a + j, by omega⟩ : Fin k) := Fin.ext (by simp; omega)
  rw [h1, Fin.append_right]

omit [AddCommGroup A] [Module K A] in
private theorem append_middle {l k : ℕ} (w : Fin l → A) (f : A) (v : Fin k → A) :
    Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v ⟨l, by omega⟩ = f := by
  have h1 : (⟨l, by omega⟩ : Fin (l + 1 + k)) =
      Fin.castAdd k (Fin.natAdd l (0 : Fin 1)) := Fin.ext rfl
  rw [h1, Fin.append_left, Fin.append_right]

/-- **Leibniz rule.** A cut of a concatenated word falls in the left word or in the right
word. It never falls inside the letter. -/
theorem deconcatenation_comp_wordConcat :
    TensorWords.deconcatenation K A ∘ₗ wordConcat =
      LinearMap.lTensor (TensorWords K A) wordConcat ∘ₗ cutLeft +
        LinearMap.rTensor (TensorWords K A) wordConcat ∘ₗ cutRight := by
  refine TensorWords.linearMap_ext_threefold K A fun l k w f v ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, cutLeft_tmul, cutRight_tmul]
  have hword := wordConcat_of_tprod (K := K) w f v
  have hL : ∀ a b, a + b ≤ l → TensorWords.subword K w a b =
      TensorWords.subword K (Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v) a b :=
    fun a b h ↦ subword_append_left w f v h
  have hR : ∀ a b, a + b ≤ k → TensorWords.subword K v a b =
      TensorWords.subword K (Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v) (l + 1 + a) b :=
    fun a b h ↦ subword_append_right w f v h
  have hf := append_middle w f v
  generalize Fin.append (Fin.append w fun _ : Fin 1 ↦ f) v = y at hword hL hR hf
  rw [hword, TensorWords.of_tprod_eq_subword, TensorWords.deconcatenation_subword,
    TensorWords.of_tprod_eq_subword K w, TensorWords.deconcatenation_subword,
    TensorWords.of_tprod_eq_subword K v, TensorWords.deconcatenation_subword, map_sum, map_sum,
    show l + 1 + k + 1 = (l + 1) + (k + 1) by omega, Finset.sum_range_add, ← hf]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, Nat.zero_add]
    rw [hL 0 i (by omega), hL i (l - i) (by omega), hR 0 k (by omega),
      wordConcat_subword y (by omega) (by omega) (by omega) (by omega)]
    congr 2
    omega
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range] at hj
    simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply,
      Nat.zero_add]
    rw [hL 0 l (by omega), hR 0 j (by omega), hR j (k - j) (by omega),
      wordConcat_subword y (by omega) (by omega) (by omega) (by omega)]
    congr 2; omega

/-- The Leibniz rule applied to a triple. -/
theorem deconcatenation_wordConcat (w : TensorWords K A) (f : A) (v : TensorWords K A) :
    TensorWords.deconcatenation K A (wordConcat ((w ⊗ₜ f) ⊗ₜ v)) =
      LinearMap.lTensor (TensorWords K A)
          (wordConcat ∘ₗ (TensorProduct.mk K _ _).flip v ∘ₗ (TensorProduct.mk K _ _).flip f)
          (TensorWords.deconcatenation K A w) +
        LinearMap.rTensor (TensorWords K A)
          (wordConcat ∘ₗ TensorProduct.mk K _ _ (w ⊗ₜ f))
          (TensorWords.deconcatenation K A v) := by
  rw [← cutLeft_tmul, ← cutRight_tmul, ← LinearMap.comp_apply, deconcatenation_comp_wordConcat]
  rfl

theorem of_zero_tprod (w : Fin 0 → A) :
    TensorWords.of K A 0 (PiTensorProduct.tprod K w) = 1 := by
  rw [TensorWords.one_eq_of_zero]
  exact TensorWords.of_tprod_congr K A fun j ↦ j.elim0

theorem wordLetter_of_ne_one {N : ℕ} (hN : N ≠ 1) (z : TensorPower K N A) :
    wordLetter (TensorWords.of K A N z) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp [wordLetter, TensorWords.reducedProjection_of_zero]
  · rw [wordLetter, LinearMap.comp_apply,
      TensorWords.reducedProjection_of_of_pos (R := K) (M := A) hpos]
    exact ReducedTensorWords.letter_of_of_ne_one (R := K) (M := A) (n := ⟨N, hpos⟩)
      (fun h ↦ hN (congrArg Subtype.val h)) z

/-- The letter component of a concatenation of pure words survives only when both words are
empty. -/
theorem wordLetter_wordConcat_of_tprod {l k : ℕ} (w : Fin l → A) (f : A) (v : Fin k → A) :
    wordLetter (wordConcat ((TensorWords.of K A l (PiTensorProduct.tprod K w) ⊗ₜ f) ⊗ₜ
        TensorWords.of K A k (PiTensorProduct.tprod K v))) =
      if l = 0 ∧ k = 0 then f else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [of_zero_tprod, of_zero_tprod, wordConcat_tmul, one_mul, mul_one, wordLetter_letterWord]
  · rw [wordConcat_of_tprod, wordLetter_of_ne_one (by omega)]

/-- The letter component of a concatenation of two blocks around a letter. -/
theorem wordLetter_wordConcat_subword {n : ℕ} (x : Fin n → A) {a e c m : ℕ} (f : A)
    (he : a + e ≤ n) (hm : c + m ≤ n) :
    wordLetter (wordConcat ((TensorWords.subword K x a e ⊗ₜ f) ⊗ₜ
        TensorWords.subword K x c m)) = if e = 0 ∧ m = 0 then f else 0 := by
  rw [TensorWords.subword_eq_of_tprod K x he, TensorWords.subword_eq_of_tprod K x hm,
    wordLetter_wordConcat_of_tprod]

/-! ### The Taylor expansion -/

/-- Cut a word twice, `w ↦ ∑ (w₁ ⊗ w₂) ⊗ w₃`. -/
def threeCut :
    TensorWords K A →ₗ[K] (TensorWords K A ⊗[K] TensorWords K A) ⊗[K] TensorWords K A :=
  LinearMap.rTensor _ (TensorWords.deconcatenation K A) ∘ₗ TensorWords.deconcatenation K A

/-- The Taylor expansion of a linear map `F : T → A`, with arbitrary value on the empty word.
It replaces each block of consecutive letters, possibly empty, by the letter `F` of it. -/
def coderiv (F : TensorWords K A →ₗ[K] A) : Module.End K (TensorWords K A) :=
  wordConcat ∘ₗ LinearMap.rTensor _ (LinearMap.lTensor _ F) ∘ₗ threeCut

/-- The Taylor expansion on a block of a tuple: the sum over the collapsed block `[a + e, a + c)`,
which may be empty. -/
theorem coderiv_subword (F : TensorWords K A →ₗ[K] A) {n : ℕ} (x : Fin n → A) (a m : ℕ) :
    coderiv F (TensorWords.subword K x a m) =
      ∑ c ∈ Finset.range (m + 1), ∑ e ∈ Finset.range (c + 1),
        wordConcat ((TensorWords.subword K x a e ⊗ₜ
          F (TensorWords.subword K x (a + e) (c - e))) ⊗ₜ
            TensorWords.subword K x (a + c) (m - c)) := by
  simp only [coderiv, threeCut, LinearMap.comp_apply, TensorWords.deconcatenation_subword,
    map_sum, LinearMap.rTensor_tmul, TensorProduct.sum_tmul, LinearMap.lTensor_tmul]

private theorem deconcatenation_coderiv_subword (F : TensorWords K A →ₗ[K] A) {n : ℕ}
    (x : Fin n → A) :
    TensorWords.deconcatenation K A (coderiv F (TensorWords.subword K x 0 n)) =
      (∑ c ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (c + 1), ∑ i ∈ Finset.range (e + 1),
        TensorWords.subword K x 0 i ⊗ₜ wordConcat ((TensorWords.subword K x i (e - i) ⊗ₜ
          F (TensorWords.subword K x e (c - e))) ⊗ₜ TensorWords.subword K x c (n - c))) +
      ∑ c ∈ Finset.range (n + 1), ∑ e ∈ Finset.range (c + 1), ∑ j ∈ Finset.range (n - c + 1),
        wordConcat ((TensorWords.subword K x 0 e ⊗ₜ F (TensorWords.subword K x e (c - e))) ⊗ₜ
          TensorWords.subword K x c j) ⊗ₜ TensorWords.subword K x (c + j) (n - c - j) := by
  rw [coderiv_subword, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [deconcatenation_wordConcat, TensorWords.deconcatenation_subword,
    TensorWords.deconcatenation_subword, map_sum, map_sum]
  simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, Nat.zero_add, Nat.sub_sub]

private theorem onTensor_coderiv_subword (F : TensorWords K A →ₗ[K] A) {n : ℕ}
    (x : Fin n → A) :
    JainFirst.ParityHochschild.onTensor (coderiv F)
        (TensorWords.deconcatenation K A (TensorWords.subword K x 0 n)) =
      (∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (k + 1), ∑ e ∈ Finset.range (c + 1),
        wordConcat ((TensorWords.subword K x 0 e ⊗ₜ F (TensorWords.subword K x e (c - e))) ⊗ₜ
          TensorWords.subword K x c (k - c)) ⊗ₜ TensorWords.subword K x k (n - k)) +
      ∑ k ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - k + 1), ∑ e ∈ Finset.range (c + 1),
        TensorWords.subword K x 0 k ⊗ₜ wordConcat ((TensorWords.subword K x k e ⊗ₜ
          F (TensorWords.subword K x (k + e) (c - e))) ⊗ₜ
            TensorWords.subword K x (k + c) (n - k - c)) := by
  rw [TensorWords.deconcatenation_subword, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [JainFirst.ParityHochschild.onTensor, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, coderiv_subword, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    Nat.zero_add, Nat.sub_sub]

/-- **Co-Leibniz rule.** The Taylor expansion of any linear map is a coderivation. -/
theorem isCoderivation_coderiv (F : TensorWords K A →ₗ[K] A) :
    ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) (coderiv F) := by
  unfold ParityHochschild.IsCoderivation
  refine TensorWords.linearMap_ext K A fun n x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorWords.of_tprod_eq_subword,
    deconcatenation_coderiv_subword, onTensor_coderiv_subword]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · rw [← sum_triangle_right]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_cancel_left, Nat.sub_sub]
  · rw [sum_triangle_left]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Nat.add_sub_cancel_left, Nat.add_sub_add_left, Nat.sub_sub]

/-- The letter component of the Taylor expansion of `F` is `F`. -/
theorem wordLetter_comp_coderiv (F : TensorWords K A →ₗ[K] A) :
    wordLetter ∘ₗ coderiv F = F := by
  refine TensorWords.linearMap_ext K A fun n x ↦ ?_
  rw [LinearMap.comp_apply, TensorWords.of_tprod_eq_subword, coderiv_subword, map_sum]
  rw [Finset.sum_eq_single n]
  · rw [map_sum, Finset.sum_eq_single 0]
    · rw [wordLetter_wordConcat_subword x _ (by omega) (by omega)]
      simp
    · intro e he he0
      simp only [Finset.mem_range] at he
      rw [wordLetter_wordConcat_subword x _ (by omega) (by omega), ite_eq_right (by omega)]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · intro c hc hcn
    simp only [Finset.mem_range] at hc
    rw [map_sum]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    simp only [Finset.mem_range] at he
    rw [wordLetter_wordConcat_subword x _ (by omega) (by omega), ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

@[simp]
theorem wordLetter_coderiv (F : TensorWords K A →ₗ[K] A) (z : TensorWords K A) :
    wordLetter (coderiv F z) = F z :=
  LinearMap.congr_fun (wordLetter_comp_coderiv F) z

/-! ### Determinedness by the letter component -/

/-- The counit annihilates the values of a coderivation. -/
theorem counit_comp_eq_zero {f : Module.End K (TensorWords K A)}
    (hf : ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f) :
    TensorWords.counit K A ∘ₗ f = 0 := by
  set ε := TensorWords.counit K A
  set Δ := TensorWords.deconcatenation K A
  let μ : TensorWords K A ⊗[K] TensorWords K A →ₗ[K] K :=
    TensorProduct.lift ((LinearMap.mul K K).compl₁₂ ε ε)
  have hl (u : TensorWords K A) : LinearMap.rTensor _ ε (Δ u) = (1 : K) ⊗ₜ u :=
    LinearMap.congr_fun (TensorWords.rTensor_counit_comp_deconcatenation K A) u
  have hr (u : TensorWords K A) : LinearMap.lTensor _ ε (Δ u) = u ⊗ₜ (1 : K) :=
    LinearMap.congr_fun (TensorWords.lTensor_counit_comp_deconcatenation K A) u
  have h1 : μ ∘ₗ TensorProduct.map f LinearMap.id =
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (ε ∘ₗ f) LinearMap.id) ∘ₗ
        LinearMap.lTensor _ ε := by
    apply TensorProduct.ext'
    intro u v
    simp [μ]
  have h2 : μ ∘ₗ TensorProduct.map LinearMap.id f =
      TensorProduct.lift ((LinearMap.mul K K).compl₁₂ LinearMap.id (ε ∘ₗ f)) ∘ₗ
        LinearMap.rTensor _ ε := by
    apply TensorProduct.ext'
    intro u v
    simp [μ]
  have h0 : μ = TensorProduct.lift ((LinearMap.mul K K).compl₁₂ ε LinearMap.id) ∘ₗ
      LinearMap.lTensor _ ε := by
    apply TensorProduct.ext'
    intro u v
    simp [μ]
  apply LinearMap.ext
  intro z
  have hμ (u : TensorWords K A) : μ (Δ u) = ε u := by
    rw [h0, LinearMap.comp_apply, hr]
    simp
  have hz := congrArg μ (LinearMap.congr_fun hf z)
  simp only [LinearMap.comp_apply, ParityHochschild.onTensor, LinearMap.add_apply,
    map_add] at hz
  rw [hμ, ← LinearMap.comp_apply μ, h1, ← LinearMap.comp_apply μ, h2, LinearMap.comp_apply,
    LinearMap.comp_apply, hl, hr] at hz
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    LinearMap.mul_apply', LinearMap.comp_apply, mul_one, one_mul] at hz
  change ε (f z) = 0
  have h2z : ε (f z) + ε (f z) = ε (f z) + 0 := by rw [← hz, add_zero]
  exact add_left_cancel h2z

/-- A coderivation annihilating the empty word restricts to a coderivation of the reduced tensor
coalgebra. -/
theorem isCoderivation_restrict {f : Module.End K (TensorWords K A)}
    (hf : ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f) (h₁ : f 1 = 0) :
    ReducedTensorWords.IsCoderivation K
      (TensorWords.reducedProjection K A ∘ₗ f ∘ₗ TensorWords.reducedInclusion K A) := by
  set P := TensorProduct.map (TensorWords.reducedProjection K A)
    (TensorWords.reducedProjection K A)
  set r := TensorWords.reducedProjection K A ∘ₗ f ∘ₗ TensorWords.reducedInclusion K A
  have hpi (w : ReducedTensorWords K A) :
      TensorWords.reducedProjection K A (TensorWords.reducedInclusion K A w) = w :=
    TensorWords.reducedProjection_reducedInclusion K A w
  have hleft (z : TensorWords K A) :
      P (TensorWords.deconcatenation K A z) =
        ReducedTensorWords.deconcatenation K A (TensorWords.reducedProjection K A z) :=
    LinearMap.congr_fun (TensorWords.map_reducedProjection_comp_deconcatenation K A) z
  have hl : P ∘ₗ TensorProduct.map f LinearMap.id ∘ₗ
      TensorProduct.map (TensorWords.reducedInclusion K A) (TensorWords.reducedInclusion K A) =
      LinearMap.rTensor (ReducedTensorWords K A) r := by
    apply TensorProduct.ext'
    intro u v
    simp [P, r, hpi]
  have hr : P ∘ₗ TensorProduct.map LinearMap.id f ∘ₗ
      TensorProduct.map (TensorWords.reducedInclusion K A) (TensorWords.reducedInclusion K A) =
      LinearMap.lTensor (ReducedTensorWords K A) r := by
    apply TensorProduct.ext'
    intro u v
    simp [P, r, hpi]
  rw [ReducedTensorWords.isCoderivation_iff]
  apply LinearMap.ext
  intro w
  have h := congrArg P (LinearMap.congr_fun hf (TensorWords.reducedInclusion K A w))
  have hl' := LinearMap.congr_fun hl (ReducedTensorWords.deconcatenation K A w)
  have hr' := LinearMap.congr_fun hr (ReducedTensorWords.deconcatenation K A w)
  simp only [LinearMap.comp_apply] at hl' hr' h
  rw [hleft, TensorWords.deconcatenation_comp_reducedInclusion_apply] at h
  simp only [ParityHochschild.onTensor, LinearMap.add_apply, map_add, TensorProduct.map_tmul,
    LinearMap.id_apply, h₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    TensorWords.reducedProjection_one, zero_add, add_zero, P, hl', hr'] at h
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, r] using h

/-- **Determinedness.** A coderivation of the coaugmented tensor coalgebra whose letter component
vanishes is zero. No condition on its value at the empty word is needed. -/
theorem eq_zero_of_wordLetter_comp_eq_zero {f : Module.End K (TensorWords K A)}
    (hf : ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f)
    (hl : wordLetter ∘ₗ f = 0) : f = 0 := by
  have h₁ : f 1 = 0 := by
    have h := JainFirst.ParityHochschild.coderiv_empty_isLetter f hf
    rw [← wordLetter_eq, ← letterWord_eq, ← LinearMap.comp_apply wordLetter f, hl,
      LinearMap.zero_apply, map_zero] at h
    exact h.symm
  have hr := isCoderivation_restrict hf h₁
  have hzero : TensorWords.reducedProjection K A ∘ₗ f ∘ₗ TensorWords.reducedInclusion K A = 0 := by
    refine hr.eq_of_letter_comp_eq ?_ ?_
    · rw [ReducedTensorWords.isCoderivation_iff]
      simp
    · rw [LinearMap.comp_zero]
      change (wordLetter ∘ₗ f) ∘ₗ TensorWords.reducedInclusion K A = 0
      rw [hl, LinearMap.zero_comp]
  have hε := counit_comp_eq_zero hf
  apply LinearMap.ext
  intro z
  rw [← TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit K A z, map_add,
    Algebra.algebraMap_eq_smul_one, map_smul, h₁, smul_zero, add_zero,
    ← TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit K A
      (f (TensorWords.reducedInclusion K A _))]
  have h2 := LinearMap.congr_fun hzero (TensorWords.reducedProjection K A z)
  have h3 := LinearMap.congr_fun hε (TensorWords.reducedInclusion K A
    (TensorWords.reducedProjection K A z))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2 h3
  rw [h2, h3, map_zero, map_zero, add_zero, LinearMap.zero_apply]

/-- The coderivations of the coaugmented tensor coalgebra. -/
def coderivations : Submodule K (Module.End K (TensorWords K A)) where
  carrier := {f | ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f}
  zero_mem' := by simp [ParityHochschild.IsCoderivation, ParityHochschild.onTensor]
  add_mem' {f g} hf hg := by
    change ParityHochschild.IsCoderivation _ f at hf
    change ParityHochschild.IsCoderivation _ g at hg
    change ParityHochschild.IsCoderivation _ (f + g)
    unfold ParityHochschild.IsCoderivation at *
    rw [LinearMap.comp_add, hf, hg, ← LinearMap.add_comp]
    congr 1
    simp only [ParityHochschild.onTensor, TensorProduct.map_add_left,
      TensorProduct.map_add_right]
    abel
  smul_mem' c f hf := by
    change ParityHochschild.IsCoderivation _ f at hf
    change ParityHochschild.IsCoderivation _ (c • f)
    unfold ParityHochschild.IsCoderivation at *
    rw [LinearMap.comp_smul, hf]
    simp only [ParityHochschild.onTensor, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, LinearMap.add_comp, LinearMap.smul_comp, smul_add]

theorem mem_coderivations {f : Module.End K (TensorWords K A)} :
    f ∈ coderivations ↔
      ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f :=
  Iff.rfl

/-- Every coderivation is the Taylor expansion of its letter component. -/
theorem eq_coderiv {f : Module.End K (TensorWords K A)}
    (hf : ParityHochschild.IsCoderivation (TensorWords.deconcatenation K A) f) :
    f = coderiv (wordLetter ∘ₗ f) := by
  have hd : f + (-1 : K) • coderiv (wordLetter ∘ₗ f) ∈ coderivations :=
    coderivations.add_mem (mem_coderivations.mpr hf)
      (coderivations.smul_mem _ (mem_coderivations.mpr (isCoderivation_coderiv _)))
  have h := eq_zero_of_wordLetter_comp_eq_zero (mem_coderivations.mp hd)
    (by rw [LinearMap.comp_add, LinearMap.comp_smul, wordLetter_comp_coderiv, neg_one_smul,
      add_neg_cancel])
  apply LinearMap.ext
  intro z
  have hz := LinearMap.congr_fun h z
  rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, ← sub_eq_add_neg,
    LinearMap.zero_apply, sub_eq_zero] at hz
  exact hz

/-- **Taylor correspondence.** Coderivations of the coaugmented tensor coalgebra are the linear
maps from tensor words to letters, including arity zero. -/
def taylorEquiv : (coderivations : Submodule K (Module.End K (TensorWords K A))) ≃ₗ[K]
    (TensorWords K A →ₗ[K] A) where
  toFun f := wordLetter ∘ₗ f.val
  invFun F := ⟨coderiv F, isCoderivation_coderiv F⟩
  left_inv f := Subtype.ext (eq_coderiv f.property).symm
  right_inv F := wordLetter_comp_coderiv F
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

theorem taylorEquiv_apply (f : (coderivations : Submodule K (Module.End K (TensorWords K A)))) :
    taylorEquiv f = wordLetter ∘ₗ f.val := by
  rfl

theorem taylorEquiv_symm_apply (F : TensorWords K A →ₗ[K] A) :
    (taylorEquiv.symm F).val = coderiv F := by
  rfl

end JainFirst.HochschildBar
