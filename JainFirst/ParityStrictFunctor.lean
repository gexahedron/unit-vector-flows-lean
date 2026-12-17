module

public import JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.AInfinityCohomology
import all JainFirst.CurvedAInfinity

/-!
# Strict parity A∞ comparisons

A family of even linear Hom maps commuting with every positive-arity operation
extends to a parity A∞ functor with zero higher components. Surjectivity on
endomorphism cohomology forces preservation of cohomological units.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory

universe u v v' w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u, v', w} K O}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

namespace StrictComparison

variable (i : ∀ X Y, Q.hom X Y →ₗ[K] Q'.hom X Y)

/-- Components of a strict comparison: only the unary component is nonzero. -/
def components : FunctorComponents (Q := Q) (Q' := Q') id := by
  intro n X
  by_cases h : n = 1
  · subst n
    exact
      { toFun := fun x ↦ i (X 0) (X 1) (x 0)
        map_update_add' := by intro _ x j a b; fin_cases j; simp
        map_update_smul' := by intro _ x j c a; fin_cases j; simp }
  · exact 0

omit [CharP K 2] in
/-- On a unary tuple the strict comparison is its given Hom map. -/
theorem components_one (X : Fin 2 → O)
    (x : ∀ j : Fin 1, Q.hom (X j.castSucc) (X j.succ)) :
    components i 1 X x = i (X 0) (X 1) (x 0) := by
  simp only [components, dite_eq_left]
  rfl

omit [CharP K 2] in
/-- Every higher component of a strict comparison vanishes. -/
theorem components_eq_zero {n : ℕ} (hn : n ≠ 1) (X : Fin (n + 1) → O) :
    components i n X = 0 := by
  simp only [components, dite_eq_right hn]

omit [CharP K 2] in
/-- The unary linear map of a strict comparison is its specified Hom map. -/
theorem first_eq (X Y : O) : (components i).first X Y = i X Y := by
  apply LinearMap.ext
  intro a
  rw [FunctorComponents.first_apply, components_one]
  rfl

omit [CharP K 2] in
/-- The binary component of a strict comparison vanishes. -/
theorem second_eq_zero {X Y Z : O} (a : Q.hom X Y) (b : Q.hom Y Z) :
    (components i).second a b = 0 := by
  simp only [FunctorComponents.second, components_eq_zero i (n := 2) (by decide),
    zero_apply]

omit [CharP K 2] in
private theorem extend_eq_zero {n : ℕ} (hn : n ≠ 1) (X : Fin (n + 1) → O)
    (a : Fin n → Q.ambient) : (components i).extend X a = 0 := by
  simp only [FunctorComponents.extend, components_eq_zero i hn,
    LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    zero_apply, map_zero]

omit [CharP K 2] in
private theorem extend_one (X Y : O) (a : Q.ambient) :
    (components i).extend ![X, Y] ![a] = Q'.ι X Y (i X Y (Q.π X Y a)) := by
  simp only [FunctorComponents.extend, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, components_one]
  rfl

omit [CharP K 2] in
private theorem extend_arity_one {n : ℕ} (hn : n = 1) (X : Fin (n + 1) → O)
    (a : Fin n → Q.ambient) :
    (components i).extend X a = Q'.ι (X 0) (X (Fin.last n))
      (i _ _ (Q.π (X 0) (X (Fin.last n)) (a ⟨0, by omega⟩))) := by
  subst n
  simp only [FunctorComponents.extend, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, components_one]
  rfl

private theorem sourceSum_succ (C : AInfinityCategory Q) (m : ℕ)
    (X : Fin (m + 1 + 1) → O) (a : Fin (m + 1) → Q.ambient) :
    (components i).sourceSum C X a = Q'.ι (X 0) (X (Fin.last (m + 1)))
      (i _ _ (C.m (m + 1) X (fun j ↦ Q.π (X j.castSucc) (X j.succ) (a j)))) := by
  classical
  let s₀ : Fin (m + 1) := ⟨m, by omega⟩
  let p₀ : Fin (m + 1 - (s₀.succ : ℕ) + 1) := ⟨0, by dsimp [s₀]; omega⟩
  unfold FunctorComponents.sourceSum
  rw [Finset.sum_eq_single s₀]
  · rw [Finset.sum_eq_single p₀]
    · let b : AInfinityBlock (m + 1) := ⟨s₀.succ, p₀⟩
      have hI : b.innerPath X = X := by
        funext j
        apply congrArg X
        exact Fin.ext (by simp [b, s₀, p₀])
      have ha : b.innerInputs a = a := by
        funext j
        apply congrArg a
        exact Fin.ext (by simp [b, s₀, p₀])
      have houter : b.outerArity = 1 := by
        dsimp [b, s₀, p₀, AInfinityBlock.outerArity, AInfinityBlock.tail,
          AInfinityBlock.start, AInfinityBlock.length]
        omega
      change (components i).extend (b.outerPath X)
        (b.replaceInputs a (C.m.extend (b.innerPath X) (b.innerInputs a))) = _
      rw [extend_arity_one i houter]
      have hrepl (z : Q.ambient) : b.replaceInputs a z ⟨0, by omega⟩ = z := by
        simp [b, s₀, p₀, AInfinityBlock.replaceInputs]
      have hb0 : b.outerPath X 0 = X 0 := congrArg Prod.fst (b.outer_endpoints X)
      have hbn : b.outerPath X (Fin.last b.outerArity) = X (Fin.last (m + 1)) :=
        congrArg Prod.snd (b.outer_endpoints X)
      rw [hrepl, hI, ha, hb0, hbn, C.m.extend_apply]
      dsimp only [b, s₀, p₀, AInfinityBlock.length, Fin.val_succ, Fin.val_mk]
      rw [Q.π_ι]
    · intro p hp hne
      exact (hne (Fin.ext (by have := p.isLt; dsimp [s₀, p₀] at *; omega))).elim
    · simp
  · intro s hs hne
    apply Finset.sum_eq_zero
    intro p hp
    apply extend_eq_zero
    have hsl : s.val < m := by
      have hslt := s.isLt
      have hsne : s.val ≠ m := fun h ↦ hne (Fin.ext h)
      omega
    have hpl := p.isLt
    dsimp only [AInfinityBlock.outerArity, AInfinityBlock.start, AInfinityBlock.tail,
      AInfinityBlock.length, Fin.val_succ]
    omega
  · simp

private theorem cuts_length_of_all_one {n k : ℕ} (c : FunctorComponents.Cuts n k)
    (h : ∀ j, (FunctorComponents.block c j).length = 1) : k = n := by
  have hval : ∀ j : Fin (k + 1), (c.val j : ℕ) = j := by
    intro j
    induction j using Fin.induction with
    | zero => exact congrArg Fin.val c.property.2.1
    | succ j ih =>
      have hj : (c.val j.succ : ℕ) - c.val j.castSucc = 1 := h j
      have hi : (c.val j.castSucc : ℕ) = j.val := ih
      have hmono : (c.val j.castSucc : ℕ) < c.val j.succ :=
        c.property.1 j.castSucc_lt_succ
      change (c.val j.succ : ℕ) = j.val + 1
      omega
  have he := hval (Fin.last k)
  rw [c.property.2.2] at he
  simpa using he.symm

private theorem targetSum_succ (D : AInfinityCategory Q') (m : ℕ)
    (X : Fin (m + 1 + 1) → O) (a : Fin (m + 1) → Q.ambient) :
    (components i).targetSum D X a = D.m.extend X
      (fun j ↦ Q'.ι (X j.castSucc) (X j.succ)
        (i _ _ (Q.π (X j.castSucc) (X j.succ) (a j)))) := by
  classical
  unfold FunctorComponents.targetSum
  rw [Finset.sum_eq_single (Fin.last m)]
  · let c : FunctorComponents.Cuts (m + 1) (m + 1) :=
      ⟨id, strictMono_id, rfl, rfl⟩
    have huniq (d : FunctorComponents.Cuts (m + 1) (m + 1)) : d = c := by
      apply Subtype.ext
      exact d.property.1.eq_id
    change (∑ d : FunctorComponents.Cuts (m + 1) (m + 1),
      D.m.extend (id ∘ X ∘ d.val) (fun j ↦
        (components i).extend ((FunctorComponents.block d j).innerPath X)
          ((FunctorComponents.block d j).innerInputs a))) = _
    rw [Fintype.sum_eq_single c (fun d hd ↦ (hd (huniq d)).elim)]
    have hpath : id ∘ X ∘ c.val = X := rfl
    rw [hpath]
    apply congrArg (D.m.extend X)
    funext j
    have hb : (FunctorComponents.block c j).length = 1 := by
      dsimp [FunctorComponents.block, c, AInfinityBlock.length]
      omega
    rw [extend_arity_one i hb]
    have hbeg : (FunctorComponents.block c j).innerPath X 0 = X j.castSucc := by
      apply congrArg X
      apply Fin.ext
      simp [FunctorComponents.block, c]
    have hend : (FunctorComponents.block c j).innerPath X
        (Fin.last (FunctorComponents.block c j).length) = X j.succ := by
      apply congrArg X
      apply Fin.ext
      change j.val + (j.val + 1 - j.val) = j.val + 1
      omega
    have hain : (FunctorComponents.block c j).innerInputs a ⟨0, by omega⟩ = a j := by
      apply congrArg a
      apply Fin.ext
      simp [FunctorComponents.block, c]
    rw [hbeg, hend, hain]
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro c hc
    have hex : ∃ j, (FunctorComponents.block c j).length ≠ 1 := by
      by_contra hnot
      push Not at hnot
      have he := cuts_length_of_all_one c hnot
      apply hne
      apply Fin.ext
      dsimp only [Fin.val_last]
      omega
    obtain ⟨j, hj⟩ := hex
    exact (D.m.extend (id ∘ X ∘ c.val)).map_coord_zero j
      (extend_eq_zero i hj _ _)
  · simp

variable (C D)
  (hop : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
    i (X 0) (X (Fin.last n)) (C.m n X x) =
      D.m n X (fun j ↦ i _ _ (x j)))
  (hgrade : ∀ (X Y : O) (p : ZMod 2) (a : Q.hom X Y),
    a ∈ (Q.grading X Y).piece p → i X Y a ∈ (Q'.grading X Y).piece p)

/-- An even comparison commuting with all operations defines a strict parity A∞ functor. -/
@[expose]
def functor : C.ParityFunctor D where
  obj := id
  component := components i
  degree {n} hn X p x hx := by
    by_cases h : n = 1
    · subst n
      rw [components_one]
      change i (X 0) (X 1) (x 0) ∈
        (Q'.grading (X 0) (X 1)).piece ((∑ j, p j) + (1 - 1 : ZMod 2))
      simpa only [Fin.sum_univ_one, sub_self, add_zero] using
        hgrade (X 0) (X 1) (p 0) (x 0) (hx 0)
    · rw [components_eq_zero i h]
      exact Submodule.zero_mem _
  chain X Y x := by
    rw [first_eq]
    have h := hop 1 (by decide) ![X, Y] (Fin.snoc (fun j ↦ j.elim0) x)
    change i X Y (C.m.differential X Y x) =
      D.m.differential X Y (i X Y x)
    change i X Y ((C.m 1 ![X, Y]).curryRight (fun j ↦ j.elim0) x) =
      (D.m 1 ![X, Y]).curryRight (fun j ↦ j.elim0) (i X Y x)
    rw [MultilinearMap.curryRight_apply, MultilinearMap.curryRight_apply]
    refine h.trans ?_
    apply MultilinearMap.congr_arg
    funext j
    fin_cases j
    rfl
  binary X Y Z x y := by
    simp only [first_eq, second_eq_zero, add_zero, map_zero, zero_add]
    have h := hop 2 (by decide) ![X, Y, Z]
      (Fin.cons x (Fin.snoc (fun j ↦ j.elim0) y))
    change i X Z (C.m 2 ![X, Y, Z] (Fin.cons x (Fin.snoc (fun j ↦ j.elim0) y))) =
      D.m 2 ![X, Y, Z]
        (Fin.cons (i X Y x) (Fin.snoc (fun j ↦ j.elim0) (i Y Z y)))
    refine h.trans ?_
    apply MultilinearMap.congr_arg
    funext j
    fin_cases j <;> rfl
  higher {n} hn X x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    dsimp only
    change (components i).sourceSum C X
      (fun j ↦ Q.ι (X j.castSucc) (X j.succ) (x j)) = _
    rw [sourceSum_succ, targetSum_succ]
    simp only [Q.π_ι, D.m.extend_included]
    exact congrArg (Q'.ι (X 0) (X (Fin.last (m + 1)))) (hop (m + 1) (by omega) X x)

/-- The strict comparison acts as the identity on objects. -/
@[simp]
theorem functor_obj (X : O) : (functor C D i hop hgrade).obj X = X := rfl

/-- The unary component of the strict comparison is its specified Hom map. -/
@[simp]
theorem functor_first (X Y : O) :
    (functor C D i hop hgrade).component.first X Y = i X Y := by
  exact first_eq i X Y

end StrictComparison
end JainFirst.AInfinityCategory
