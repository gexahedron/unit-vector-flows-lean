module

public import JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import Mathlib.Order.Fin.Basic

/-!
# One-sided twisted complexes in characteristic two

An object is a finite ordered list of shifted objects with a strictly upper triangular
degree-one matrix. Its Maurer–Cartan equation uses the path operations of the original
category. The same finite path formula gives the pushforward matrix for an A∞ functor.
-/

public noncomputable section

namespace JainFirst.AInfinityCategory

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

namespace OneSidedTwistedComplex

private def path {l n : ℕ} (i j : Fin l) (middle : Fin n → Fin l) : Fin (n + 1 + 1) → Fin l :=
  Fin.cons i (Fin.snoc middle j)

private theorem path_start {l n : ℕ} (i j : Fin l) (middle : Fin n → Fin l) :
    path i j middle 0 = i :=
  Fin.cons_zero ..

private theorem path_end {l n : ℕ} (i j : Fin l) (middle : Fin n → Fin l) :
    path i j middle (Fin.last (n + 1)) = j := by
  rw [path, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

variable {l : ℕ} {label : Fin l → O}

/-- Evaluation of the positive-arity terms of the Maurer–Cartan expression on a matrix. -/
def maurerCartan (label : Fin l → O) (δ : ∀ i j, Q.hom (label i) (label j))
    (i j : Fin l) : Q.hom (label i) (label j) :=
  Q.π (label i) (label j) <|
    ∑ k : Fin l, ∑ mid : Fin k.val → Fin l,
      let p := path i j mid
      C.m.extend (label ∘ p) (fun a ↦ Q.ι (label (p a.castSucc)) (label (p a.succ))
        (δ (p a.castSucc) (p a.succ)))

private theorem exists_nonincrease {n : ℕ} (p : Fin (n + 1) → Fin l)
    (h : l < n + 1) : ∃ i : Fin n, p i.succ ≤ p i.castSucc := by
  by_contra! hmono
  have hcard := Fintype.card_le_of_injective p (Fin.strictMono_iff_lt_succ.mpr hmono).injective
  simp only [Fintype.card_fin] at hcard
  omega

/-- Any path of at least as many edges as vertices contains a zero matrix entry, so its
contribution to the Maurer–Cartan equation vanishes. -/
theorem operation_eq_zero_of_long_path {n : ℕ} (p : Fin (n + 1) → Fin l)
    (δ : ∀ i j, Q.hom (label i) (label j))
    (hδ : ∀ i j, j ≤ i → δ i j = 0) (h : l ≤ n) :
    C.m n (label ∘ p) (fun a ↦ δ (p a.castSucc) (p a.succ)) = 0 := by
  obtain ⟨i, hi⟩ := exists_nonincrease p (by omega)
  exact (C.m n (label ∘ p)).map_coord_zero i (hδ _ _ hi)

end OneSidedTwistedComplex

/-- An object of the one-sided twisted-complex construction over a parity-graded A∞ category. -/
structure OneSidedTwistedComplex where
  /-- The number of summands. -/
  length : ℕ
  /-- The underlying object of each summand. -/
  label : Fin length → O
  /-- The shift of each summand. -/
  shift : Fin length → ZMod 2
  /-- The matrix of twisting cochains. -/
  δ (i j : Fin length) : Q.hom (label i) (label j)
  /-- Nonzero twisting entries point strictly forward. -/
  triangular (i j : Fin length) (h : j ≤ i) : δ i j = 0
  /-- Each entry has degree one with its source and target shifted. -/
  degree (i j : Fin length) :
    δ i j ∈ (Q.grading (label i) (label j)).piece (1 + shift j - shift i)
  /-- The equations of Maurer–Cartan, entry by entry. -/
  equation (i j : Fin length) : OneSidedTwistedComplex.maurerCartan C label δ i j = 0

namespace OneSidedTwistedComplex

/-- The complex consisting of one shifted object and no twisting entries. -/
def single (X : O) (s : ZMod 2) : C.OneSidedTwistedComplex where
  length := 1
  label _ := X
  shift _ := s
  δ _ _ := 0
  triangular _ _ _ := rfl
  degree _ _ := Submodule.zero_mem _
  equation i j := by
    unfold maurerCartan
    calc
      _ = Q.π X X 0 := congrArg (Q.π X X) ?_
      _ = 0 := map_zero _
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun mid _ ↦ ?_
    exact (C.m.extend (fun _ ↦ X)).map_coord_zero (0 : Fin (k.val + 1)) (map_zero _)

variable {C}

/-- All summands of a twisted complex have the same underlying object. -/
def BuiltFrom (T : C.OneSidedTwistedComplex) (A : O) : Prop :=
  ∀ i, T.label i = A

/-- The total Hom cochain module between two complexes is a matrix of original Hom cochains. -/
abbrev HomCochains (T S : C.OneSidedTwistedComplex) :=
  ∀ i : Fin T.length, ∀ j : Fin S.length, Q.hom (T.label i) (S.label j)

/-- The homogeneous part of the Hom matrix has the corresponding shifted degree in each entry. -/
def homPiece (T S : C.OneSidedTwistedComplex) (p : ZMod 2) : Submodule K (HomCochains T S) :=
  Submodule.pi Set.univ fun i ↦ Submodule.pi Set.univ fun j ↦
    (Q.grading (T.label i) (S.label j)).piece (p + S.shift j - T.shift i)

private def differentialTerm (T S : C.OneSidedTwistedComplex) (i : Fin T.length)
    (j : Fin S.length) {a b : ℕ} (before : Fin a → Fin T.length) (after : Fin b → Fin S.length) :
    HomCochains T S →ₗ[K] Q.hom (T.label i) (S.label j) :=
  let left := Fin.cons i before
  let right := Fin.snoc after j
  let vertices := (Fin.append (T.label ∘ left) (S.label ∘ right)) ∘
    (finCongr (Nat.add_assoc (a + 1) b 1))
  let inputs : Fin a ⊕ (Unit ⊕ Fin b) → Q.ambient :=
    Sum.elim (fun k ↦ Q.ι _ _ (T.δ (left k.castSucc) (left k.succ))) <|
      Sum.elim (fun _ ↦ 0) (fun k ↦ Q.ι _ _ (S.δ (right k.castSucc) (right k.succ)))
  let marked := ((C.m.extend vertices).domDomCongr (Fin.oneSlotEquiv a b).symm).toLinearMap
    inputs (.inr (.inl ()))
  Q.π (T.label i) (S.label j) ∘ₗ marked ∘ₗ
    Q.ι (T.label (left (Fin.last a))) (S.label (right 0)) ∘ₗ
    LinearMap.proj (right 0) ∘ₗ LinearMap.proj (left (Fin.last a))

/-- The twisted Hom differential formula, summing over all twists on either side of the
marked Hom input. The upper triangularity gives the finite bounds on the two lengths. -/
def homDifferential (T S : C.OneSidedTwistedComplex) : HomCochains T S →ₗ[K] HomCochains T S :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    ∑ a : Fin (T.length + 1), ∑ b : Fin (S.length + 1),
      ∑ before : Fin a.val → Fin T.length, ∑ after : Fin b.val → Fin S.length,
        differentialTerm T S i j before after

private theorem sum_twisting_degrees {n : ℕ} (s : Fin (n + 1) → ZMod 2) :
    (∑ i : Fin n, (1 + s i.succ - s i.castSucc)) + (1 - n : ZMod 2) =
      1 + s (Fin.last n) - s 0 := by
  have ht : (∑ i : Fin n, (s i.succ - s i.castSucc)) = s (Fin.last n) - s 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (s 0),
      add_comm (s (Fin.last n)), ← Fin.sum_univ_succ, ← Fin.sum_univ_castSucc]
  have he (i : Fin n) : (1 : ZMod 2) + s i.succ - s i.castSucc =
      1 + (s i.succ - s i.castSucc) := by abel
  simp only [he, Finset.sum_add_distrib, ht, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_one]
  abel

variable {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {D : AInfinityCategory Q'} (F : C.ParityFunctor D) (T : C.OneSidedTwistedComplex)

/-- The twisting matrix under a functor. Each entry is the sum of the functor components
evaluated on the paths of twisting entries between its endpoints. -/
def mapTwisting (i j : Fin T.length) : Q'.hom (F.obj (T.label i)) (F.obj (T.label j)) :=
  Q'.π (F.obj (T.label i)) (F.obj (T.label j)) <|
    ∑ k : Fin T.length, ∑ mid : Fin k.val → Fin T.length,
      let p := path i j mid
      F.component.extend (T.label ∘ p) (fun a ↦
        Q.ι (T.label (p a.castSucc)) (T.label (p a.succ)) (T.δ (p a.castSucc) (p a.succ)))

/-- Pushing forward a twisting matrix preserves strict upper triangularity. -/
theorem mapTwisting_triangular (i j : Fin T.length) (h : j ≤ i) :
    mapTwisting F T i j = 0 := by
  unfold mapTwisting
  rw [show (∑ k : Fin T.length, ∑ mid : Fin k.val → Fin T.length,
    F.component.extend (T.label ∘ path i j mid) (fun a ↦
      Q.ι _ _ (T.δ ((path i j mid) a.castSucc) ((path i j mid) a.succ)))) = 0 from ?_,
    map_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun mid _ ↦ ?_
  let p := path i j mid
  suffices he : ∃ a : Fin (k.val + 1), p a.succ ≤ p a.castSucc by
    obtain ⟨a, ha⟩ := he
    exact (F.component.extend (T.label ∘ p)).map_coord_zero a (by rw [T.triangular _ _ ha,
      map_zero])
  by_contra! hmono
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr hmono
  have hlt : (0 : Fin (k.val + 1 + 1)) < Fin.last (k.val + 1) := by
    exact Nat.succ_pos _
  exact (not_lt_of_ge h) <| by simpa only [p, path_start, path_end] using hp hlt

/-- The pushed-forward matrix entries have degree one in the shifted Hom modules. -/
theorem mapTwisting_degree (i j : Fin T.length) :
    mapTwisting F T i j ∈
      (Q'.grading (F.obj (T.label i)) (F.obj (T.label j))).piece (1 + T.shift j - T.shift i) := by
  unfold mapTwisting
  simp only [map_sum]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun mid _ ↦ ?_
  let p := path i j mid
  let x := fun a : Fin (k.val + 1) ↦ T.δ (p a.castSucc) (p a.succ)
  have h := F.degree (Nat.succ_pos k.val) (T.label ∘ p)
    (fun a ↦ 1 + T.shift (p a.succ) - T.shift (p a.castSucc)) x
    (fun a ↦ T.degree (p a.castSucc) (p a.succ))
  have hd := sum_twisting_degrees (T.shift ∘ p)
  dsimp only [Function.comp_apply] at hd
  rw [hd] at h
  have hi : p 0 = i := path_start i j mid
  have hj : p (Fin.last (k.val + 1)) = j := path_end i j mid
  change Q'.π (F.obj (T.label i)) (F.obj (T.label j))
    (F.component.extend (T.label ∘ p) (fun a ↦
      Q.ι ((T.label ∘ p) a.castSucc) ((T.label ∘ p) a.succ) (x a))) ∈ _
  rw [FunctorComponents.extend_included]
  have hh (i' j' : Fin T.length) (hi' : p 0 = i') (hj' : p (Fin.last (k.val + 1)) = j') :
      Q'.π (F.obj (T.label i')) (F.obj (T.label j'))
          (Q'.ι (F.obj (T.label (p 0))) (F.obj (T.label (p (Fin.last (k.val + 1)))))
            (F.component (k.val + 1) (T.label ∘ p) x)) ∈
        (Q'.grading (F.obj (T.label i')) (F.obj (T.label j'))).piece
          (1 + T.shift j' - T.shift i') := by
    subst i'
    subst j'
    rw [Q'.π_ι]
    exact h
  exact hh i j hi hj

end OneSidedTwistedComplex

end JainFirst.AInfinityCategory
