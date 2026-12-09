module

public import JainFirst.ParityDGCategory
public import JainFirst.HomotopyUnitPair
import all JainFirst.ParityDGCategory
import all JainFirst.HomotopyUnitPair
import Mathlib.Tactic.FinCases

/-!
# The contractible strict-unit DG category

At each object this is the two-dimensional algebra with even unit `c`, odd `f`,
`d f = c`, `f² = 0`, and `c f = f c = f`. Its Hom modules vanish off the diagonal.
It is a concrete strictly unital, acyclic category, including in characteristic two.
It supplies the contractible factor in an e-plus/f extension of a DG model.
-/

public noncomputable section

open TauCeti

namespace JainFirst.PaperFaithful.CO2.ContractibleUnits

set_option backward.isDefEq.respectTransparency false

variable (k O : Type*) [CommRing k]

/-- A scalar on the object diagonal and zero away from that diagonal. -/
abbrev Diagonal (X Y : O) := PLift (X = Y) → k

private theorem diagonal_eq_zero {X Y : O} (h : X ≠ Y) (a : Diagonal k O X Y) :
    a = 0 := by
  funext e
  exact (h e.down).elim

/-- Composition of scalar diagonal coefficients. -/
@[expose] def diagonalComp (X Y Z : O) :
    Diagonal k O X Y →ₗ[k] Diagonal k O Y Z →ₗ[k] Diagonal k O X Z := by
  classical
  exact
    { toFun := fun a ↦
        { toFun := fun b h ↦ ∑ e : PLift (X = Y), a e * b ⟨e.down.symm.trans h.down⟩
          map_add' := by intro b c; ext h; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := by
            intro r b
            ext h
            simp [Finset.mul_sum, mul_left_comm] }
      map_add' := by intro a b; ext c h; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        ext b h
        simp [Finset.mul_sum, mul_assoc] }

private theorem diagonalComp_self (X : O) (a b : Diagonal k O X X)
    (h : PLift (X = X)) : diagonalComp k O X X X a b h = a h * b h := by
  classical
  change (∑ e : PLift (X = X), a e * b ⟨e.down.symm.trans h.down⟩) = a h * b h
  rw [Finset.sum_eq_single h]
  · intro e _ he
    exact (he (Subsingleton.elim _ _)).elim
  · simp

private theorem diagonalComp_assoc (W X Y Z : O)
    (a : Diagonal k O W X) (b : Diagonal k O X Y) (c : Diagonal k O Y Z) :
    diagonalComp k O W Y Z (diagonalComp k O W X Y a b) c =
      diagonalComp k O W X Z a (diagonalComp k O X Y Z b c) := by
  classical
  by_cases h₁ : W = X
  · subst X
    by_cases h₂ : W = Y
    · subst Y
      by_cases h₃ : W = Z
      · subst Z
        ext h
        simp only [diagonalComp_self, mul_assoc]
      · simp only [diagonal_eq_zero k O h₃ c, map_zero]
    · simp only [diagonal_eq_zero k O h₂ b, map_zero, LinearMap.zero_apply]
  · simp only [diagonal_eq_zero k O h₁ a, map_zero, LinearMap.zero_apply]

private theorem diagonalComp_left (X Y : O) (a : Diagonal k O X Y) :
    diagonalComp k O X X Y (fun _ ↦ 1) a = a := by
  classical
  by_cases h : X = Y
  · subst Y
    ext e
    rw [diagonalComp_self, one_mul]
  · simp only [diagonal_eq_zero k O h a, map_zero]

private theorem diagonalComp_right (X Y : O) (a : Diagonal k O X Y) :
    diagonalComp k O X Y Y a (fun _ ↦ 1) = a := by
  classical
  by_cases h : X = Y
  · subst Y
    ext e
    rw [diagonalComp_self, mul_one]
  · simp only [diagonal_eq_zero k O h a, map_zero, LinearMap.zero_apply]

/-- The even/odd grading on the two diagonal coefficients. -/
@[expose] def grading (X Y : O) :
    InternalGrading k (Diagonal k O X Y × Diagonal k O X Y) (ZMod 2) :=
  (HomotopyUnitPair.concentrated 0).prod (HomotopyUnitPair.concentrated 1)

private theorem mem_grading (X Y : O) (p : ZMod 2)
    (a : Diagonal k O X Y × Diagonal k O X Y) :
    a ∈ (grading k O X Y).piece p ↔ (p = 0 ∨ a.1 = 0) ∧ (p = 1 ∨ a.2 = 0) := by
  simp only [grading, InternalGrading.prod_piece, Submodule.mem_prod,
    HomotopyUnitPair.mem_concentrated_iff]

/-- The quiver of contractible diagonal unit pairs. -/
@[expose] def quiver : ParityLinearQuiver k O :=
  ParityLinearQuiver.ofHom
    (fun X Y ↦ ModuleCat.of k (Diagonal k O X Y × Diagonal k O X Y)) (grading k O)

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom quiver

/-- The differential takes the odd coefficient to the even one. -/
@[expose] def differential (X Y : O) : Module.End k ((quiver k O).hom X Y) where
  toFun a := (a.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The unary operation in the two explicit coefficient coordinates. -/
@[simp] theorem differential_apply (X Y : O) (a : (quiver k O).hom X Y) :
    differential k O X Y a = (a.2, 0) := by simp [differential]

/-- The dual-number product, with the odd generator square zero. -/
@[expose] def comp (X Y Z : O) :
    (quiver k O).hom X Y →ₗ[k] (quiver k O).hom Y Z →ₗ[k] (quiver k O).hom X Z :=
  (((diagonalComp k O X Y Z).compl₁₂
    (LinearMap.fst _ _ _) (LinearMap.fst _ _ _)).compr₂ (LinearMap.inl _ _ _)) +
    ((((diagonalComp k O X Y Z).compl₁₂ (LinearMap.fst _ _ _) (LinearMap.snd _ _ _)) +
      ((diagonalComp k O X Y Z).compl₁₂ (LinearMap.snd _ _ _) (LinearMap.fst _ _ _))).compr₂
        (LinearMap.inr _ _ _))

private theorem comp_apply (X Y Z : O)
    (a : (quiver k O).hom X Y) (b : (quiver k O).hom Y Z) :
    comp k O X Y Z a b = (diagonalComp k O X Y Z a.1 b.1,
      diagonalComp k O X Y Z a.1 b.2 + diagonalComp k O X Y Z a.2 b.1) := by
  simp [comp]

variable [CharP k 2]

/-- The explicit contractible factor as a unital parity DG category. -/
def dgCategory : ParityDGCategory (quiver k O) where
  d := differential k O
  d_grade X Y {p} {a} ha := by
    obtain ⟨ha, hb⟩ := (mem_grading k O X Y p a).mp ha
    rw [mem_grading]
    change (p + 1 = 0 ∨ a.2 = 0) ∧ (p + 1 = 1 ∨ (0 : Diagonal k O X Y) = 0)
    fin_cases p <;> simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
  d_sq _ _ _ := rfl
  comp := comp k O
  comp_grade X Y Z {p} {q} {a} {b} ha hb := by
    obtain ⟨ha₀, ha₁⟩ := (mem_grading k O X Y p a).mp ha
    obtain ⟨hb₀, hb₁⟩ := (mem_grading k O Y Z q b).mp hb
    rw [mem_grading, comp_apply]
    fin_cases p <;> fin_cases q <;> simp_all
  leibniz X Y Z a b := by
    change differential k O X Z (comp k O X Y Z a b) =
      comp k O X Y Z (differential k O X Y a) b +
        comp k O X Y Z a (differential k O Y Z b)
    rw [comp_apply, differential_apply, differential_apply, differential_apply,
      comp_apply, comp_apply]
    simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero]
    apply Prod.ext
    · exact add_comm _ _
    · ext h
      exact (CharTwo.add_self_eq_zero (R := k) _).symm
  assoc W X Y Z a b c := by
    rw [comp_apply, comp_apply, comp_apply, comp_apply]
    apply Prod.ext
    · exact diagonalComp_assoc k O W X Y Z a.1 b.1 c.1
    · simp only [map_add, LinearMap.add_apply, diagonalComp_assoc]
      abel
  id _ := (fun _ ↦ 1, 0)
  id_grade X := (mem_grading k O X X 0 _).mpr ⟨Or.inl rfl, Or.inr rfl⟩
  d_id _ := by simp [differential]
  id_comp X Y a := by
    rw [comp_apply, diagonalComp_left, diagonalComp_left]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  comp_id X Y a := by
    rw [comp_apply, diagonalComp_right, diagonalComp_right]
    simp only [map_zero, zero_add]

/-- A primitive for the strict identity in this contractible factor. -/
theorem differential_odd_unit (X : O) :
    (dgCategory k O).d X X (0, fun _ ↦ 1) = (dgCategory k O).id X := by
  simp [dgCategory, differential]

end JainFirst.PaperFaithful.CO2.ContractibleUnits
