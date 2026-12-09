module

public import JainFirst.HochschildBarStasheff
-- The cochain membership predicate of the bar presentation.
import all JainFirst.ParityHochschild

/-!
# The suspended parity grading of the bar coalgebra

A `ZMod 2`-grading of `A` induces the suspended parity grading of the tensor words: a word of
homogeneous letters of parities `d₁, …, dₙ` has parity `∑ (dᵢ + 1)`. We construct it as the
grading by the range and kernel of an idempotent projector, without assuming freeness or
flatness of `A`. The projector keeps the homogeneous summands of even suspended parity.

A Taylor map sending homogeneous words of suspended parity `s` to letters of parity `s` has a
Taylor expansion of suspended degree one. This is the parity condition on the operations of a
parity A∞ category, since `∑ dᵢ + (2 - n) = ∑ (dᵢ + 1)` modulo two. Hence the bar differential
of an endomorphism algebra is a degree-two cochain of `JainFirst.ParityHochschild`, and its
Hochschild complex is defined for every object of a curved parity A∞ category.
-/

public noncomputable section

open TauCeti
open scoped TensorProduct BigOperators DirectSum

namespace JainFirst.HochschildBar

variable {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
  (G : InternalGrading K A (ZMod 2))

/-! ### Projections onto the pieces of `A` -/

/-- The projection onto a homogeneous piece. -/
def pieceProj (q : ZMod 2) : A →ₗ[K] A :=
  (G.piece q).subtype ∘ₗ DirectSum.component K (ZMod 2) (fun p ↦ G.piece p) q ∘ₗ
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

theorem pieceProj_apply (q : ZMod 2) (x : A) :
    pieceProj G q x = (DirectSum.decompose G.piece x q : A) := by
  simp only [pieceProj, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, Submodule.subtype_apply]
  rfl

theorem pieceProj_mem (q : ZMod 2) (x : A) : pieceProj G q x ∈ G.piece q := by
  rw [pieceProj_apply]
  exact (DirectSum.decompose G.piece x q).property

theorem pieceProj_of_mem {p q : ZMod 2} {x : A} (hx : x ∈ G.piece p) :
    pieceProj G q x = if p = q then x else 0 := by
  rw [pieceProj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same G.piece hx
  · exact DirectSum.decompose_of_mem_ne G.piece hx h

theorem sum_pieceProj (x : A) : ∑ q, pieceProj G q x = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose G.piece x]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_).symm
  rw [pieceProj_apply, DFinsupp.notMem_support_iff.mp hq]
  rfl

/-! ### The suspended parity of a word -/

/-- The suspended parity of a tuple of letter parities. -/
def suspDeg {n : ℕ} (d : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, (d i + 1)

/-- The projector of tensor words onto the homogeneous summands of even suspended parity. -/
def evenProj : Module.End K (TensorWords K A) :=
  DirectSum.toModule K ℕ (TensorWords K A) fun n ↦ TensorWords.of K A n ∘ₗ
    ∑ d ∈ Finset.univ.filter (fun d : Fin n → ZMod 2 ↦ suspDeg d = 0),
      PiTensorProduct.map fun i ↦ pieceProj G (d i)

private theorem evenProj_of_tprod {n : ℕ} (z : Fin n → A) :
    evenProj G (TensorWords.of K A n (PiTensorProduct.tprod K z)) =
      ∑ d ∈ Finset.univ.filter (fun d : Fin n → ZMod 2 ↦ suspDeg d = 0),
        TensorWords.of K A n (PiTensorProduct.tprod K fun i ↦ pieceProj G (d i) (z i)) := by
  rw [evenProj, TensorWords.of_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    ← TensorWords.of_def, LinearMap.sum_apply, map_sum]
  simp only [PiTensorProduct.map_tprod]

/-- On a word of homogeneous letters the projector is the identity or zero, according to the
suspended parity. -/
theorem evenProj_homogeneous {n : ℕ} (z : Fin n → A) (d : Fin n → ZMod 2)
    (hz : ∀ i, z i ∈ G.piece (d i)) :
    evenProj G (TensorWords.of K A n (PiTensorProduct.tprod K z)) =
      if suspDeg d = 0 then TensorWords.of K A n (PiTensorProduct.tprod K z) else 0 := by
  have hterm : ∀ d' : Fin n → ZMod 2,
      TensorWords.of K A n (PiTensorProduct.tprod K fun i ↦ pieceProj G (d' i) (z i)) =
        if d = d' then TensorWords.of K A n (PiTensorProduct.tprod K z) else 0 := by
    intro d'
    split_ifs with h
    · subst h
      refine TensorWords.of_tprod_congr K A fun i ↦ ?_
      rw [pieceProj_of_mem G (hz i), ite_eq_left rfl]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [MultilinearMap.map_coord_zero _ i (by rw [pieceProj_of_mem G (hz i), ite_eq_right hi]),
        map_zero]
  rw [evenProj_of_tprod, Finset.sum_congr rfl fun d' _ ↦ hterm d', Finset.sum_ite_eq]
  simp

/-- Every pure word is the sum of its homogeneous summands. -/
theorem of_tprod_eq_sum_homogeneous {n : ℕ} (y : Fin n → A) :
    TensorWords.of K A n (PiTensorProduct.tprod K y) =
      ∑ d : Fin n → ZMod 2,
        TensorWords.of K A n (PiTensorProduct.tprod K fun i ↦ pieceProj G (d i) (y i)) := by
  conv_lhs => rw [show y = fun i ↦ ∑ q, pieceProj G q (y i) from
    funext fun i ↦ (sum_pieceProj G (y i)).symm]
  rw [MultilinearMap.map_sum (PiTensorProduct.tprod K) (fun i q ↦ pieceProj G q (y i)), map_sum]

/-- Linear maps out of tensor words agree if they agree on words of homogeneous letters. -/
theorem linearMap_ext_homogeneous {N : Type*} [AddCommGroup N] [Module K N]
    {f g : TensorWords K A →ₗ[K] N}
    (h : ∀ (n : ℕ) (z : Fin n → A) (d : Fin n → ZMod 2), (∀ i, z i ∈ G.piece (d i)) →
      f (TensorWords.of K A n (PiTensorProduct.tprod K z)) =
        g (TensorWords.of K A n (PiTensorProduct.tprod K z))) : f = g :=
  TensorWords.linearMap_ext K A fun n y ↦ by
    rw [of_tprod_eq_sum_homogeneous G, map_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ h n _ d fun i ↦ pieceProj_mem G _ _

theorem evenProj_idem : evenProj G ∘ₗ evenProj G = evenProj G := by
  refine linearMap_ext_homogeneous G fun n z d hz ↦ ?_
  rw [LinearMap.comp_apply, evenProj_homogeneous G z d hz]
  split_ifs with h
  · rw [evenProj_homogeneous G z d hz, ite_eq_left h]
  · rw [map_zero]

/-- The suspended parity grading of the tensor words: the range and the kernel of the
projector. -/
def wordGrading : InternalGrading K (TensorWords K A) (ZMod 2) where
  piece q := if q = 0 then LinearMap.range (evenProj G) else LinearMap.ker (evenProj G)
  isInternal := by
    have h01 : (1 : ZMod 2) ≠ 0 := by decide
    rw [DirectSum.isInternal_submodule_iff_isCompl _ (Ne.symm h01) (by
      ext q
      simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      fin_cases q
      · exact Or.inl rfl
      · exact Or.inr rfl)]
    simp only [h01, ↓reduceIte]
    exact LinearMap.IsIdempotentElem.isCompl (evenProj_idem G)

theorem mem_wordGrading_iff {q : ZMod 2} {w : TensorWords K A} :
    w ∈ (wordGrading G).piece q ↔ evenProj G w = if q = 0 then w else 0 := by
  change w ∈ (if q = 0 then _ else _) ↔ _
  split_ifs with h
  · constructor
    · rintro ⟨v, rfl⟩
      exact LinearMap.congr_fun (evenProj_idem G) v
    · intro hw
      exact ⟨w, hw⟩
  · exact LinearMap.mem_ker

/-- A word of homogeneous letters lies in the piece of its suspended parity. -/
theorem of_tprod_mem_wordGrading {n : ℕ} (z : Fin n → A) (d : Fin n → ZMod 2)
    (hz : ∀ i, z i ∈ G.piece (d i)) :
    TensorWords.of K A n (PiTensorProduct.tprod K z) ∈ (wordGrading G).piece (suspDeg d) := by
  rw [mem_wordGrading_iff, evenProj_homogeneous G z d hz]

/-! ### The bar differential has degree one -/

omit [AddCommGroup A] [Module K A] in
private theorem suspDeg_append {l k : ℕ} (u : Fin l → ZMod 2) (r : ZMod 2) (v : Fin k → ZMod 2) :
    suspDeg (Fin.append (Fin.append u fun _ : Fin 1 ↦ r) v) =
      suspDeg u + (r + 1) + suspDeg v := by
  simp only [suspDeg, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.sum_univ_one]

private theorem append_mem {l k : ℕ} {u : Fin l → A} {f : A} {v : Fin k → A}
    {du : Fin l → ZMod 2} {r : ZMod 2} {dv : Fin k → ZMod 2}
    (hu : ∀ i, u i ∈ G.piece (du i)) (hf : f ∈ G.piece r) (hv : ∀ i, v i ∈ G.piece (dv i))
    (i : Fin (l + 1 + k)) :
    Fin.append (Fin.append u fun _ : Fin 1 ↦ f) v i ∈
      G.piece (Fin.append (Fin.append du fun _ : Fin 1 ↦ r) dv i) := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using hu i
    | right i => simpa only [Fin.append_left, Fin.append_right] using hf
  | right i => simpa only [Fin.append_right] using hv i

/-- The suspended parities of the positions of a tuple, indexed by natural numbers. -/
private def degSeq {n : ℕ} (d : Fin n → ZMod 2) (i : ℕ) : ZMod 2 :=
  if h : i < n then d ⟨i, h⟩ + 1 else 0

omit [AddCommGroup A] [Module K A] in
private theorem suspDeg_block {n : ℕ} (d : Fin n → ZMod 2) {a m : ℕ} (h : a + m ≤ n) :
    suspDeg (fun j : Fin m ↦ d ⟨a + j.1, by have := j.isLt; omega⟩) =
      ∑ j ∈ Finset.range m, degSeq d (a + j) := by
  rw [suspDeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degSeq, dite_eq_left (by omega)]

omit [AddCommGroup A] [Module K A] in
private theorem suspDeg_eq_sum {n : ℕ} (d : Fin n → ZMod 2) :
    suspDeg d = ∑ i ∈ Finset.range n, degSeq d i := by
  rw [suspDeg, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degSeq, dite_eq_left j.isLt]

variable {G}

/-- If a Taylor map sends homogeneous words of suspended parity `s` to letters of parity `s`, its
Taylor expansion raises the suspended parity of homogeneous words by one. -/
theorem coderiv_of_tprod_mem (F : TensorWords K A →ₗ[K] A)
    (hF : ∀ (n : ℕ) (z : Fin n → A) (d : Fin n → ZMod 2), (∀ i, z i ∈ G.piece (d i)) →
      F (TensorWords.of K A n (PiTensorProduct.tprod K z)) ∈ G.piece (suspDeg d))
    {n : ℕ} (z : Fin n → A) (d : Fin n → ZMod 2) (hz : ∀ i, z i ∈ G.piece (d i)) :
    coderiv F (TensorWords.of K A n (PiTensorProduct.tprod K z)) ∈
      (wordGrading G).piece (suspDeg d + 1) := by
  rw [TensorWords.of_tprod_eq_subword, coderiv_subword]
  refine Submodule.sum_mem _ fun c hc ↦ Submodule.sum_mem _ fun e he ↦ ?_
  simp only [Finset.mem_range] at hc he
  simp only [Nat.zero_add]
  rw [TensorWords.subword_eq_of_tprod K z (show 0 + e ≤ n by omega),
    TensorWords.subword_eq_of_tprod K z (show e + (c - e) ≤ n by omega),
    TensorWords.subword_eq_of_tprod K z (show c + (n - c) ≤ n by omega), wordConcat_of_tprod]
  have hblock := hF (c - e) _ (fun j : Fin (c - e) ↦ d ⟨e + j.1, by have := j.isLt; omega⟩)
    fun j ↦ hz _
  have hmem := of_tprod_mem_wordGrading G _ _
    (append_mem G (du := fun j : Fin e ↦ d ⟨0 + j.1, by have := j.isLt; omega⟩)
      (dv := fun j : Fin (n - c) ↦ d ⟨c + j.1, by have := j.isLt; omega⟩)
      (fun j ↦ hz _) hblock fun j ↦ hz _)
  convert hmem using 2
  rw [suspDeg_append, suspDeg_block d (show 0 + e ≤ n by omega),
    suspDeg_block d (show e + (c - e) ≤ n by omega),
    suspDeg_block d (show c + (n - c) ≤ n by omega), suspDeg_eq_sum]
  have e1 := Finset.sum_range_add (degSeq d) c (n - c)
  have e2 := Finset.sum_range_add (degSeq d) e (c - e)
  rw [show c + (n - c) = n by omega] at e1
  rw [show e + (c - e) = c by omega] at e2
  rw [e1, e2]
  simp only [Nat.zero_add]
  ring

omit [AddCommGroup A] [Module K A] in
private theorem zmod_two_cases (q : ZMod 2) : q = 0 ∨ q = 1 := by
  fin_cases q
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The projector anticommutes with a Taylor expansion of degree one, up to the expansion
itself: `P ∘ b + b ∘ P = b`. -/
theorem evenProj_comp_coderiv_add (F : TensorWords K A →ₗ[K] A)
    (hF : ∀ (n : ℕ) (z : Fin n → A) (d : Fin n → ZMod 2), (∀ i, z i ∈ G.piece (d i)) →
      F (TensorWords.of K A n (PiTensorProduct.tprod K z)) ∈ G.piece (suspDeg d)) :
    evenProj G ∘ₗ coderiv F + coderiv F ∘ₗ evenProj G = coderiv F := by
  refine linearMap_ext_homogeneous G fun n z d hz ↦ ?_
  have hb := (mem_wordGrading_iff G).mp (coderiv_of_tprod_mem F hF z d hz)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hb,
    evenProj_homogeneous G z d hz]
  rcases zmod_two_cases (suspDeg d) with hs | hs
  · rw [hs, ite_eq_left rfl, ite_eq_right (by decide), zero_add]
  · rw [hs, ite_eq_left (by decide), ite_eq_right (by decide), map_zero, add_zero]

/-- **Degree of the bar differential.** A Taylor expansion of degree one maps the suspended
parity piece `q` to the piece `q + 1`. -/
theorem coderiv_mem_wordGrading (F : TensorWords K A →ₗ[K] A)
    (hF : ∀ (n : ℕ) (z : Fin n → A) (d : Fin n → ZMod 2), (∀ i, z i ∈ G.piece (d i)) →
      F (TensorWords.of K A n (PiTensorProduct.tprod K z)) ∈ G.piece (suspDeg d))
    {q : ZMod 2} {w : TensorWords K A} (hw : w ∈ (wordGrading G).piece q) :
    coderiv F w ∈ (wordGrading G).piece (q + 1) := by
  have key := LinearMap.congr_fun (evenProj_comp_coderiv_add F hF) w
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply] at key
  rw [mem_wordGrading_iff] at hw ⊢
  rcases zmod_two_cases q with rfl | rfl
  · rw [ite_eq_left rfl] at hw
    rw [hw] at key
    rw [ite_eq_right (by decide)]
    simpa using key
  · rw [ite_eq_right (by decide)] at hw
    rw [hw, map_zero, add_zero] at key
    rw [ite_eq_left (by decide)]
    exact key

/-- A Taylor expansion of degree one is a degree-two parity Hochschild cochain. -/
theorem coderiv_mem_cochains (F : TensorWords K A →ₗ[K] A)
    (hF : ∀ (n : ℕ) (z : Fin n → A) (d : Fin n → ZMod 2), (∀ i, z i ∈ G.piece (d i)) →
      F (TensorWords.of K A n (PiTensorProduct.tprod K z)) ∈ G.piece (suspDeg d)) :
    coderiv F ∈ ParityHochschild.cochains (TensorWords.deconcatenation K A) (wordGrading G)
      (2 : ZMod 2) := by
  refine (JainFirst.ParityHochschild.mem_cochains_iff _ _).mpr
    ⟨isCoderivation_coderiv F, fun q x hx ↦ ?_⟩
  rw [show (2 - 1 : ZMod 2) = 1 by decide]
  exact coderiv_mem_wordGrading F hF hx

/-! ### The Hochschild complex of an endomorphism algebra -/

section Category

universe u v w

variable {R : Type w} [CommRing R] {O : Type u} {Q : ParityLinearQuiver.{u, v, w} R O}

omit [AddCommGroup A] [Module K A] in
private theorem suspDeg_eq {n : ℕ} (d : Fin n → ZMod 2) :
    suspDeg d = (∑ i, d i) + (2 - n : ZMod 2) := by
  rw [suspDeg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, show (2 : ZMod 2) = 0 by decide, zero_sub, ZMod.neg_eq_self_mod_two]

/-- The parity condition of a parity A∞ category is the degree-one condition on the Taylor map
of its endomorphism operations. -/
theorem taylorMap_endOperations_mem {m : Q.Operations} (hm : m.RespectsGrading) (X : O)
    {n : ℕ} (z : Fin n → Q.hom X X) (d : Fin n → ZMod 2)
    (hz : ∀ i, z i ∈ (Q.grading X X).piece (d i)) :
    taylorMap (endOperations m X) (TensorWords.of R _ n (PiTensorProduct.tprod R z)) ∈
      (Q.grading X X).piece (suspDeg d) := by
  rw [taylorMap_of_tprod, endOperations_apply, suspDeg_eq]
  exact hm n (fun _ ↦ X) d z hz

variable [CharP R 2]

/-- The bar differential of the endomorphism algebra at `X`, as a degree-two parity Hochschild
cochain. -/
def barCochain (C : CurvedAInfinityCategory Q) (X : O) :
    ParityHochschild.cochains (TensorWords.deconcatenation R (Q.hom X X))
      (wordGrading (Q.grading X X)) (2 : ZMod 2) :=
  ⟨barDifferential (endOperations C.m X), by
    rw [barDifferential_eq]
    exact coderiv_mem_cochains _ fun n z d hz ↦
      taylorMap_endOperations_mem C.respectsGrading X z d hz⟩

theorem barCochain_val (C : CurvedAInfinityCategory Q) (X : O) :
    (barCochain C X).val = barDifferential (endOperations C.m X) := by
  rfl

theorem barCochain_sq (C : CurvedAInfinityCategory Q) (X : O) :
    (barCochain C X).val ∘ₗ (barCochain C X).val = 0 :=
  C.barDifferential_sq X

/-- **The Hochschild complex of an endomorphism algebra.** The parity Hochschild complex of the
bar differential of the endomorphism operations at `X`, with differential `f ↦ b f + f b`. -/
abbrev hochschildComplex (C : CurvedAInfinityCategory Q) (X : O) :
    CochainComplex (ModuleCat R) (ZMod 2) :=
  ParityHochschild.complex (barCochain C X) (barCochain_sq C X)

/-- The Hochschild cohomology of the endomorphism algebra at `X`. -/
abbrev hochschildCohomology (C : CurvedAInfinityCategory Q) (X : O) (p : ZMod 2) :=
  ParityHochschild.cohomology (barCochain C X) (barCochain_sq C X) p

end Category

end JainFirst.HochschildBar
