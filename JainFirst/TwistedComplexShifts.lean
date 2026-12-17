module

public import JainFirst.OneSidedTwistedComplex
import all JainFirst.OneSidedTwistedComplex
import Mathlib.Tactic.FinCases

/-!
# Shifts and Hom gradings for one-sided twisted complexes

A simultaneous parity shift of all summands leaves the underlying twisting matrix unchanged.
The Hom cochain module is internally graded by the entrywise shifted parities.
-/

public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

/-- Shift every summand by the indicated parity. Over a characteristic-two ring the same
twisting cochains give the shifted object. -/
@[expose]
def shiftBy (T : C.OneSidedTwistedComplex) (s : ZMod 2) : C.OneSidedTwistedComplex :=
  { T with
    shift := fun i ↦ T.shift i + s
    degree := fun i j ↦ by
      convert T.degree i j using 2
      abel }

/-- The zero shift acts as the identity on twisted objects. -/
@[simp]
theorem shiftBy_zero (T : C.OneSidedTwistedComplex) : T.shiftBy 0 = T := by
  cases T
  simp [shiftBy]

/-- Successive shifts act by the sum of their parities. -/
theorem shiftBy_add (T : C.OneSidedTwistedComplex) (s t : ZMod 2) :
    (T.shiftBy s).shiftBy t = T.shiftBy (s + t) := by
  cases T
  simp [shiftBy, add_assoc]

/-- A parity shift relabels the homogeneous pieces of the Hom cochain module. -/
theorem homPiece_shiftBy (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2) :
    homPiece (T.shiftBy s) (S.shiftBy t) p = homPiece T S (p + t - s) := by
  unfold homPiece
  change Submodule.pi Set.univ (fun i : Fin T.length ↦
    Submodule.pi Set.univ (fun j : Fin S.length ↦
      (Q.grading (T.label i) (S.label j)).piece (p + (S.shift j + t) - (T.shift i + s)))) = _
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  abel

/-- The twisted Hom differential is unchanged on the underlying total module by shifting
either object. -/
theorem homDifferential_shiftBy (T S : C.OneSidedTwistedComplex) (s t : ZMod 2) :
    homDifferential (T.shiftBy s) (S.shiftBy t) = homDifferential T S := by
  unfold homDifferential
  rfl

/-- Membership in the parity piece is tested at each matrix entry. -/
theorem mem_homPiece_iff (T S : C.OneSidedTwistedComplex) (p : ZMod 2) (f : HomCochains T S) :
    f ∈ homPiece T S p ↔ ∀ i j,
      f i j ∈ (Q.grading (T.label i) (S.label j)).piece (p + S.shift j - T.shift i) := by
  simp only [homPiece, Submodule.mem_pi, Set.mem_univ, forall_const]

private theorem all_parities : (Set.univ : Set (ZMod 2)) = {0, 1} := by
  ext p
  have hp : p = 0 ∨ p = 1 := by
    fin_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
  simpa only [Set.mem_univ, true_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using hp

private theorem entry_isCompl (T S : C.OneSidedTwistedComplex) (i : Fin T.length)
    (j : Fin S.length) :
    IsCompl ((Q.grading (T.label i) (S.label j)).piece (0 + S.shift j - T.shift i))
      ((Q.grading (T.label i) (S.label j)).piece (1 + S.shift j - T.shift i)) := by
  let e : ZMod 2 ≃ ZMod 2 := Equiv.addRight (S.shift j - T.shift i)
  have hp : (Set.univ : Set (ZMod 2)) = {e 0, e 1} := by
    rw [← Set.image_univ_of_surjective e.surjective, all_parities, Set.image_insert_eq,
      Set.image_singleton]
  have h := (Q.grading (T.label i) (S.label j)).isInternal.isCompl
    (e.injective.ne (by decide : (0 : ZMod 2) ≠ 1)) hp
  change IsCompl ((Q.grading (T.label i) (S.label j)).piece (0 + (S.shift j - T.shift i)))
    ((Q.grading (T.label i) (S.label j)).piece (1 + (S.shift j - T.shift i))) at h
  simpa only [sub_eq_add_neg, add_assoc] using h

/-- The homogeneous submodules of twisted Hom cochains form an internal parity grading. -/
@[expose]
def homCochainGrading (T S : C.OneSidedTwistedComplex) :
    InternalGrading K (HomCochains T S) (ZMod 2) where
  piece := homPiece T S
  isInternal := by
    apply (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : ZMod 2) ≠ 1)
      all_parities).mpr
    constructor
    · rw [Submodule.disjoint_def]
      intro f h₀ h₁
      funext i j
      exact Submodule.disjoint_def.mp (entry_isCompl T S i j).disjoint _
        ((mem_homPiece_iff T S 0 f).mp h₀ i j) ((mem_homPiece_iff T S 1 f).mp h₁ i j)
    · apply codisjoint_iff.mpr
      apply top_unique
      intro f _
      have hex (i : Fin T.length) (j : Fin S.length) :
          ∃ x ∈ (Q.grading (T.label i) (S.label j)).piece (0 + S.shift j - T.shift i),
            ∃ y ∈ (Q.grading (T.label i) (S.label j)).piece (1 + S.shift j - T.shift i),
              x + y = f i j := by
        apply Submodule.mem_sup.mp
        rw [(entry_isCompl T S i j).sup_eq_top]
        trivial
      choose x hx y hy heq using hex
      exact Submodule.mem_sup.mpr ⟨x, (mem_homPiece_iff T S 0 x).mpr hx,
        y, (mem_homPiece_iff T S 1 y).mpr hy, funext (fun i ↦ funext (heq i))⟩

/-- The parity-graded quiver of all twisted complexes and their Hom cochains. -/
@[expose]
def homQuiver (C : AInfinityCategory Q) : ParityLinearQuiver K C.OneSidedTwistedComplex :=
  ParityLinearQuiver.ofHom (fun T S ↦ ModuleCat.of K (HomCochains T S)) homCochainGrading

/-- A cochain between one-summand objects is specified by its sole matrix entry. -/
def singleCochainEquiv (X Y : O) (s t : ZMod 2) :
    HomCochains (single C X s) (single C Y t) ≃ₗ[K] Q.hom X Y where
  toFun f := f (0 : Fin 1) (0 : Fin 1)
  invFun f _ _ := f
  left_inv f := by
    funext i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For single-summand objects, the Hom grading is the original grading with the two
summand shifts accounted for. -/
theorem singleCochainEquiv_mem_piece (X Y : O) (s t p : ZMod 2)
    (f : HomCochains (single C X s) (single C Y t)) :
    singleCochainEquiv X Y s t f ∈ (Q.grading X Y).piece (p + t - s) ↔
      f ∈ homPiece (single C X s) (single C Y t) p := by
  rw [mem_homPiece_iff]
  constructor
  · intro h i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    change f (0 : Fin 1) (0 : Fin 1) ∈ (Q.grading X Y).piece (p + t - s)
    exact h
  · intro h
    exact h (0 : Fin 1) (0 : Fin 1)

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
