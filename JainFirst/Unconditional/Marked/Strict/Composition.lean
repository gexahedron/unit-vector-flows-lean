module

public import JainFirst.Unconditional.Marked.Strict.BarFunctor
import all JainFirst.ParityBarPaths
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity

/-!
# Composition of parity A∞ functors out of a category on a finite object type

For `F : C → D` and `G : D → E`, where `C` lives on a finite type of objects (the targets are
arbitrary), the composite `ParityFunctor.compFin F G` has object map `G.obj ∘ F.obj` and the
components read off the bar coalgebra:

`(G ∘ F)ₙ(X) = edge part of lTaylor G (coalgHom (lTaylor F) (word X x))`,

i.e. the usual sum over decompositions into consecutive blocks
(`compFin_component_eq_sum`). The functor equations are proved in the bar coalgebra:
`F̂ ∘ D_C = D_D ∘ F̂` on path words (`intertwine_subword`), `Ĝ ∘ F̂` has Taylor map
`lTaylor G ∘ F̂`, and the letter identity of the composite follows by associativity.

`compFin_first` identifies the unary component, and `compFin_component_strict` computes the
composite after a strict functor; these are the facts used by the strict-model assembly.
-/

public noncomputable section

open scoped TensorProduct BigOperators
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.BarPaths
open JainFirst.AInfinityCategory.FunctorComponents

namespace JainFirst.Unconditional.Marked.Strict

universe u uq vq up vp ur vr w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} [Fintype O] [DecidableEq O]

section Blocks

variable {OQ : Type uq} {Q : ParityLinearQuiver.{uq, vq, w} K OQ}

omit [CharP K 2] [Fintype O] in
/-- A block of a path word is zero or a path word. -/
theorem subword_letters_cases (ℓ : O → OQ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) (s len : ℕ) :
    subword K (letters ℓ X x) s len = 0 ∨
      ∃ (m : ℕ) (hm : 0 < m) (Y : Fin (m + 1) → O) (y : Tuple (Q := Q) ℓ Y),
        subword K (letters ℓ X x) s len = word ℓ hm Y y := by
  by_cases h : 0 < len ∧ s + len ≤ n
  · right
    let b : AInfinityBlock n := ⟨⟨len, by omega⟩, ⟨s, by change s < n - len + 1; omega⟩⟩
    exact ⟨len, h.1, b.innerPath X, b.innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x,
      subword_eq_word ℓ X x b h.1⟩
  · left
    rcases Nat.eq_zero_or_pos len with rfl | hl
    · exact subword_length_zero K _ s
    · exact subword_eq_zero_of_lt_add K _ (by omega)

end Blocks

section Intertwine

variable {OQ : Type uq} {Q : ParityLinearQuiver.{uq, vq, w} K OQ}
  {OP : Type up} {P : ParityLinearQuiver.{up, vp, w} K OP}
  (C : AInfinityCategory Q) (D : AInfinityCategory P) (ℓ : O → OQ) {f : OQ → OP}
  (T : FunctorComponents (Q := Q) (Q' := P) f)

/-- The coalgebra map of functor components along a labelling. -/
abbrev barMap : BarWords (Q := Q) ℓ →ₗ[K] BarWords (Q := P) (f ∘ ℓ) :=
  coalgHom K (lTaylor (alongComp ℓ T))

/-- The letter identity gives `F̂ ∘ D_C = D_D ∘ F̂` on every block of every path word. -/
theorem intertwine_subword (h : FunctorLetter C D ℓ T) {n : ℕ} (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) (len s : ℕ) :
    barMap ℓ T (barDiff C ℓ (subword K (letters ℓ X x) s len)) =
      barDiff D (f ∘ ℓ) (barMap ℓ T (subword K (letters ℓ X x) s len)) := by
  have hb := twistedCoLeibniz_intertwine (isCoalgHom_coalgHom (R := K) (lTaylor (alongComp ℓ T)))
    (isCoderivation_coderiv K (lTaylor (alongFam ℓ C.m)))
    (isCoderivation_coderiv K (lTaylor (alongFam (f ∘ ℓ) D.m)))
  have hz := subword_eq_zero_of_letter hb (letters ℓ X x) (fun s' len' ↦ by
    rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply]
    change letter K _ (coalgHom K _ _) + letter K _ (coderiv K _ _) = 0
    rw [← LinearMap.comp_apply (letter K _), letter_comp_coalgHom, letter_coderiv_apply]
    rcases subword_letters_cases ℓ X x s' len' with h0 | ⟨m, hm, Y, y, hw⟩
    · simp only [h0, map_zero, add_zero]
    · rw [hw]
      change lTaylor (alongComp ℓ T) (barDiff C ℓ _) + _ = 0
      rw [h m hm Y y]
      exact add_self_eq_zero' (K := K) _) len s
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hz
  exact eq_of_add_eq_zero' (K := K) hz

end Intertwine

section Composite

variable {Q₀ : ParityLinearQuiver.{u, vq, w} K O}
  {OP : Type up} {P : ParityLinearQuiver.{up, vp, w} K OP}
  {OR : Type ur} {R : ParityLinearQuiver.{ur, vr, w} K OR}
  {C : AInfinityCategory Q₀} {D : AInfinityCategory P} {E : AInfinityCategory R}

private theorem barDiff_eq_differential (C : AInfinityCategory Q₀) :
    barDiff C id = BarPaths.differential C id := rfl

/-- The Taylor map of `G` after the coalgebra map of `F`, on the bar coalgebra of `C`. -/
abbrev compTaylor (F : C.ParityFunctor D) (G : D.ParityFunctor E) :
    BarWords (Q := Q₀) id →ₗ[K] Edges (Q := R) (G.obj ∘ F.obj) :=
  lTaylor (alongComp F.obj G.component) ∘ₗ barMap id F.component

/-- The components of the composite functor. -/
@[expose] def compComponents (F : C.ParityFunctor D) (G : D.ParityFunctor E) :
    FunctorComponents (Q := Q₀) (Q' := R) (G.obj ∘ F.obj) :=
  extract (compTaylor F G)

variable (F : C.ParityFunctor D) (G : D.ParityFunctor E)

omit [CharP K 2] [Fintype O] [DecidableEq O] in
theorem alongComp_id {OP' : Type up} {P' : ParityLinearQuiver.{up, vp, w} K OP'} {g : O → OP'}
    (T : FunctorComponents (Q := Q₀) (Q' := P') g) :
    alongComp (O := O) id T = T := rfl

theorem lTaylor_compComponents_word {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q₀) id X) :
    lTaylor (alongComp id (compComponents F G)) (word id hn X x) =
      compTaylor F G (word id hn X x) := by
  rw [alongComp_id, compComponents]
  exact lTaylor_extract_word (endpointLocal_lTaylor_comp_coalgHom (alongComp F.obj G.component)
    (alongComp id F.component)) hn X x

theorem coalgHom_compComponents_subword {n : ℕ} (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q₀) id X) (len s : ℕ) :
    coalgHom K (lTaylor (alongComp id (compComponents F G))) (subword K (letters id X x) s len) =
      barMap F.obj G.component (barMap id F.component (subword K (letters id X x) s len)) := by
  have hb := twistedCoLeibniz_add
    (isCoalgHom_coalgHom (R := K) (lTaylor (alongComp id (compComponents F G))))
    ((isCoalgHom_coalgHom (R := K) (lTaylor (alongComp F.obj G.component))).comp
      (isCoalgHom_coalgHom (R := K) (lTaylor (alongComp id F.component))))
  have hz := subword_eq_zero_of_letter hb (letters id X x) (fun s' len' ↦ by
    rw [LinearMap.add_apply, map_add, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (letter K _) (coalgHom K _), letter_comp_coalgHom,
      ← LinearMap.comp_apply (letter K _) (coalgHom K _), letter_comp_coalgHom]
    rcases subword_letters_cases id X x s' len' with h0 | ⟨m, hm, Y, y, hw⟩
    · simp only [h0, map_zero, add_zero]
    · rw [hw, lTaylor_compComponents_word F G hm Y y]
      exact add_self_eq_zero' (K := K) _) len s
  rw [LinearMap.add_apply, LinearMap.comp_apply] at hz
  exact eq_of_add_eq_zero' (K := K) hz

theorem functorLetter_compComponents :
    FunctorLetter C E id (compComponents F G) := by
  intro n hn X x
  have hw : word id hn X x = subword K (letters id X x) 0 n := by
    rw [word, of_tprod_eq_subword K hn]
  -- source side: through the expansion of the differential
  have hsrc : lTaylor (alongComp id (compComponents F G)) (barDiff C id (word id hn X x)) =
      compTaylor F G (barDiff C id (word id hn X x)) := by
    rw [barDiff_eq_differential, differential_word, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ lTaylor_compComponents_word F G _ _ _
  rw [hsrc]
  change lTaylor (alongComp F.obj G.component) (barMap id F.component (barDiff C id _)) = _
  rw [hw, intertwine_subword C D id F.component (functorLetter_of_parityFunctor C D id F) X x n 0,
    coalgHom_compComponents_subword F G X x n 0, ← hw]
  change lTaylor (alongComp F.obj G.component)
      (barDiff D F.obj (coalgHom K (lTaylor (alongComp id F.component)) (word id hn X x))) = _
  rw [coalgHom_lTaylor_word (alongComp id F.component)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  exact functorLetter_of_parityFunctor D E F.obj G _ _ _ _

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem project_mem {OP' : Type up} {P' : ParityLinearQuiver.{up, vp, w} K OP'}
    {a b a' b' : OP'} (ha : a = a') (hb : b = b') {q : ZMod 2} {v : P'.hom a b}
    (hv : v ∈ (P'.grading a b).piece q) : P'.π a' b' (P'.ι a b v) ∈ (P'.grading a' b').piece q := by
  subst ha hb
  simpa only [P'.π_ι] using hv

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem sum_cuts_telescope {n k : ℕ} (c : Cuts n (k + 1)) (φ : ℕ → ZMod 2) :
    ∑ i : Fin (k + 1), (φ (c.1 i.succ) - φ (c.1 i.castSucc)) = φ n - φ 0 := by
  let g : ℕ → ZMod 2 := fun t ↦ if h : t < k + 2 then φ (c.1 ⟨t, h⟩) else 0
  have h1 : ∀ i : Fin (k + 1), φ (c.1 i.succ) - φ (c.1 i.castSucc) = g (i + 1) - g i := by
    intro i
    simp only [g, dite_eq_left (show (i : ℕ) + 1 < k + 2 by omega),
      dite_eq_left (show (i : ℕ) < k + 2 by omega)]
    rfl
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Fin.sum_univ_eq_sum_range (fun i ↦ g (i + 1) - g i),
    Finset.sum_range_sub]
  simp only [g, dite_eq_left (show k + 1 < k + 2 by omega), dite_eq_left (show 0 < k + 2 by omega)]
  have h0 : (c.1 ⟨0, by omega⟩ : ℕ) = 0 := by rw [show (⟨0, _⟩ : Fin (k + 2)) = 0 from rfl, c.2.2.1]; rfl
  have hn : (c.1 ⟨k + 1, by omega⟩ : ℕ) = n := by
    rw [show (⟨k + 1, _⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, c.2.2.2]; rfl
  rw [h0, hn]

/-- Degrees of the composite components. -/
theorem compComponents_mem_grade {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (p : Fin n → ZMod 2) (x : ∀ i : Fin n, Q₀.hom (X i.castSucc) (X i.succ))
    (hx : ∀ i, x i ∈ (Q₀.grading (X i.castSucc) (X i.succ)).piece (p i)) :
    compComponents F G n X x ∈ (R.grading (G.obj (F.obj (X 0))) (G.obj (F.obj (X (Fin.last n))))).piece
      ((∑ i, p i) + (1 - n : ZMod 2)) := by
  classical
  let p' : ℕ → ZMod 2 := fun m ↦ if h : m < n then p ⟨m, h⟩ else 0
  let S : ℕ → ZMod 2 := fun t ↦ ∑ m ∈ Finset.range t, p' m
  have hS : ∀ a L, ∑ j : Fin L, p' (a + j) = S (a + L) - S a := by
    intro a L
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ p' (a + j))]
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih, show a + (L + 1) = (a + L) + 1 by omega]
      simp only [S, Finset.sum_range_succ]
      ring
  rw [compComponents, extract_apply _ hn]
  have hc : compTaylor F G (word id hn X x) = lTaylor (alongComp F.obj G.component)
      (coalgHom K (lTaylor (alongComp id F.component)) (word id hn X x)) := rfl
  rw [hc, coalgHom_lTaylor_word (alongComp id F.component), map_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [map_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun c _ ↦ ?_
  erw [lTaylor_word (alongComp F.obj G.component) (Nat.succ_pos k.1) (X ∘ c.1)]
  have he : ((X ∘ c.1) 0, (X ∘ c.1) (Fin.last (k.1 + 1))) = (X 0, X (Fin.last n)) := by
    simp only [Function.comp_apply, c.2.2.1, c.2.2.2]
  rw [edgeIn_apply_eq he]
  -- degrees of the block values
  let q : Fin (k.1 + 1) → ZMod 2 := fun i ↦
    (∑ j : Fin (cutBlock c i).length, (cutBlock c i).innerInputs p j) +
      (1 - (cutBlock c i).length : ZMod 2)
  have hq : ∀ i, (lTaylor (alongComp id F.component) (subword K (letters id X x)
      (c.1 i.castSucc) ((c.1 i.succ : ℕ) - c.1 i.castSucc))) (edge (X ∘ c.1) i) ∈
      (P.grading (F.obj ((X ∘ c.1) i.castSucc)) (F.obj ((X ∘ c.1) i.succ))).piece (q i) := by
    intro i
    have hb : 0 < (cutBlock c i).length := by
      have := cuts_val_lt c (Fin.castSucc_lt_succ (i := i))
      change 0 < (c.1 i.succ : ℕ) - c.1 i.castSucc
      omega
    rw [lTaylor_block (alongComp id F.component) X x c i, edgeIn_apply_eq (block_endpoints c X i)]
    have be := block_endpoints c X i
    refine project_mem (P' := P) (congrArg (fun e ↦ F.obj e.1) be)
      (congrArg (fun e ↦ F.obj e.2) be) ?_
    exact F.degree hb _ _ _ (BarPaths.innerTuple_mem id X x p hx (cutBlock c i))
  have hG := G.degree (Nat.succ_pos k.1) (F.obj ∘ X ∘ c.1) q _ hq
  refine project_mem (P' := R) (congrArg (fun e ↦ G.obj (F.obj e.1)) he)
    (congrArg (fun e ↦ G.obj (F.obj e.2)) he) ?_
  -- the degree identity
  have hsum : ∑ i : Fin (k.1 + 1), q i =
      (∑ i, p i) - (n : ZMod 2) + ((k.1 + 1 : ℕ) : ZMod 2) := by
    have h1 : ∀ i : Fin (k.1 + 1), q i = (S (c.1 i.succ) - S (c.1 i.castSucc)) + 1 -
        (((c.1 i.succ : ℕ) : ZMod 2) - ((c.1 i.castSucc : ℕ) : ZMod 2)) := by
      intro i
      have hle := le_of_lt (cuts_val_lt c (Fin.castSucc_lt_succ (i := i)))
      have := (c.1 i.succ).isLt
      simp only [q]
      rw [show (∑ j : Fin (cutBlock c i).length, (cutBlock c i).innerInputs p j) =
        ∑ j : Fin (cutBlock c i).length, p' ((cutBlock c i).start + j) from
          Finset.sum_congr rfl fun j _ ↦ by
            have h1 : (cutBlock c i).start = (c.1 i.castSucc : ℕ) := rfl
            have h2 : (cutBlock c i).length = (c.1 i.succ : ℕ) - c.1 i.castSucc := rfl
            have h3 := (c.1 i.succ).isLt
            have h4 := j.isLt
            simp only [p', AInfinityBlock.innerInputs]
            rw [dite_eq_left (by omega)]]
      rw [hS]
      change S ((c.1 i.castSucc : ℕ) + ((c.1 i.succ : ℕ) - c.1 i.castSucc)) - S (c.1 i.castSucc) +
          (1 - (((c.1 i.succ : ℕ) - c.1 i.castSucc : ℕ) : ZMod 2)) = _
      rw [Nat.add_sub_cancel' (Fin.le_iff_val_le_val.mp hle), Nat.cast_sub
        (Fin.le_iff_val_le_val.mp hle)]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    have t1 := sum_cuts_telescope c S
    have t2 := sum_cuts_telescope c (fun m ↦ (m : ZMod 2))
    have hSn : S n = ∑ i, p i := by
      simp only [S, p']
      rw [Finset.sum_range fun m ↦ if h : m < n then p ⟨m, h⟩ else 0]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left j.isLt]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at t1 t2 ⊢
    rw [t1, t2, hSn]
    simp [S]
    ring
  have key : (∑ i, p i) + (1 - n : ZMod 2) =
      (∑ i, q i) + (1 - ((k.1 + 1 : ℕ) : ZMod 2)) := by
    rw [hsum]
    ring
  rw [key]
  exact hG

/-- The composite of parity A∞ functors out of a category on a finite object type. -/
@[expose] def compFin : C.ParityFunctor E :=
  parityFunctorOfLetter C E (compComponents F G)
    (fun hn X p x hx ↦ compComponents_mem_grade F G hn X p x hx)
    (functorLetter_compComponents F G)

theorem compFin_obj : (compFin F G).obj = G.obj ∘ F.obj := rfl

/-- The components of the composite, read off the bar coalgebra. -/
theorem compFin_component {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q₀) id X) :
    (compFin F G).component n X x =
      lTaylor (alongComp F.obj G.component)
        (coalgHom K (lTaylor (alongComp id F.component)) (word id hn X x)) (X 0, X (Fin.last n)) := by
  change extract (compTaylor F G) n X x = _
  rw [extract_apply _ hn X x]
  rfl

/-- The composite as a sum over decompositions into consecutive blocks. -/
theorem compFin_component_eq_sum {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q₀) id X) :
    (compFin F G).component n X x =
      ∑ k : Fin n, ∑ c : Cuts n (k.1 + 1),
        lTaylor (alongComp F.obj G.component) (word F.obj k.1.succ_pos (X ∘ c.1) fun i ↦
          lTaylor (alongComp id F.component) (subword K (letters id X x) (c.1 i.castSucc)
            ((c.1 i.succ : ℕ) - c.1 i.castSucc)) (edge (X ∘ c.1) i)) (X 0, X (Fin.last n)) := by
  rw [compFin_component F G hn, coalgHom_lTaylor_word (alongComp id F.component), map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, Finset.sum_apply]
  rfl

end Composite

end JainFirst.Unconditional.Marked.Strict
