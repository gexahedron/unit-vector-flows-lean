module

public import JainFirst.StrictifyUnitSplitting
import all JainFirst.CurvedAInfinity

/-!
# The first higher unit defect under binary chain unit laws

The full ternary Leibniz identity, including nonclosed inputs, shows that insertion of a
binary chain unit into the ternary operation is a chain map of odd degree. In particular,
duplicating a unit gives an odd chain endomorphism. These are identities needed by unit
normalization; they do not assert that these chain maps vanish or are nullhomotopic.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.Strictify

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

private theorem double_zero {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

private theorem eq_of_sum_zero {V : Type*} [AddCommGroup V] [Module K V]
    {a b : V} (h : a + b = 0) : a = b := by
  have hh := congrArg (· + b) h
  simpa only [add_assoc, double_zero (K := K) b, add_zero, zero_add] using hh

/-- The ternary Stasheff identity on arbitrary cochains, in characteristic two. -/
theorem differential_ternary {W X Y Z : O}
    (a : Q.hom W X) (b : Q.hom X Y) (c : Q.hom Y Z) :
    C.m.differential W Z (C.m.ternary a b c) +
      C.m.ternary (C.m.differential W X a) b c +
      C.m.ternary a (C.m.differential X Y b) c +
      C.m.ternary a b (C.m.differential Y Z c) =
        C.m.comp W Y Z (C.m.comp W X Y a b) c +
          C.m.comp W X Z a (C.m.comp X Y Z b c) := by
  let x : ∀ j : Fin 3, Q.hom (![W, X, Y, Z] j.castSucc) (![W, X, Y, Z] j.succ) :=
    Fin.cons a (Fin.cons b (Fin.snoc (fun j ↦ j.elim0) c))
  have hs := C.positiveStasheff_eq_zero ![W, X, Y, Z] x
  have hx : (fun j : Fin 3 ↦ Q.ι (![W, X, Y, Z] j.castSucc)
      (![W, X, Y, Z] j.succ) (x j)) = ![Q.ι W X a, Q.ι X Y b, Q.ι Y Z c] := by
    funext j
    fin_cases j <;> rfl
  rw [hx, C.m.positive_three] at hs
  simp only [ParityLinearQuiver.Operations.extend_one,
    ParityLinearQuiver.Operations.extend_two, ParityLinearQuiver.Operations.extend_three] at hs
  apply eq_of_sum_zero (K := K)
  apply Q.inclusion_injective W Z
  simpa only [← map_add, map_zero, add_assoc, add_comm, add_left_comm] using hs

private theorem ternary_zero_left {W X Y Z : O}
    (b : Q.hom X Y) (c : Q.hom Y Z) : C.m.ternary (0 : Q.hom W X) b c = 0 :=
  (C.m 3 ![W, X, Y, Z]).map_coord_zero 0 rfl

private theorem ternary_zero_middle {W X Y Z : O}
    (a : Q.hom W X) (c : Q.hom Y Z) : C.m.ternary a (0 : Q.hom X Y) c = 0 :=
  (C.m 3 ![W, X, Y, Z]).map_coord_zero 1 rfl

private theorem ternary_zero_right {W X Y Z : O}
    (a : Q.hom W X) (b : Q.hom X Y) : C.m.ternary a b (0 : Q.hom Y Z) = 0 :=
  (C.m 3 ![W, X, Y, Z]).map_coord_zero 2 rfl

variable (U : C.CohomologicalUnits)
  (hleft : ∀ X Y (a : Q.hom X Y), C.m.comp X X Y (U.cycle X : Q.hom X X) a = a)
  (hright : ∀ X Y (a : Q.hom X Y), C.m.comp X Y Y a (U.cycle Y : Q.hom Y Y) = a)

include hleft in
/-- A source-unit ternary insertion is an odd bilinear chain map on arbitrary cochains. -/
theorem ternary_unit_left_chain {X Y Z : O} (a : Q.hom X Y) (b : Q.hom Y Z) :
    C.m.differential X Z (C.m.ternary (U.cycle X : Q.hom X X) a b) =
      C.m.ternary (U.cycle X : Q.hom X X) (C.m.differential X Y a) b +
        C.m.ternary (U.cycle X : Q.hom X X) a (C.m.differential Y Z b) := by
  have h := differential_ternary C (U.cycle X : Q.hom X X) a b
  rw [LinearMap.mem_ker.mp (U.cycle X).property, ternary_zero_left,
    add_zero, hleft, hleft, double_zero (K := K)] at h
  exact eq_of_sum_zero (K := K) (by simpa only [add_assoc] using h)

include hleft hright in
/-- A middle-unit ternary insertion is an odd bilinear chain map on arbitrary cochains. -/
theorem ternary_unit_middle_chain {W X Y : O} (a : Q.hom W X) (b : Q.hom X Y) :
    C.m.differential W Y (C.m.ternary a (U.cycle X : Q.hom X X) b) =
      C.m.ternary (C.m.differential W X a) (U.cycle X : Q.hom X X) b +
        C.m.ternary a (U.cycle X : Q.hom X X) (C.m.differential X Y b) := by
  have h := differential_ternary C a (U.cycle X : Q.hom X X) b
  rw [LinearMap.mem_ker.mp (U.cycle X).property, ternary_zero_middle,
    add_zero, hright, hleft, double_zero (K := K)] at h
  exact eq_of_sum_zero (K := K) (by simpa only [add_assoc] using h)

include hright in
/-- A target-unit ternary insertion is an odd bilinear chain map on arbitrary cochains. -/
theorem ternary_unit_right_chain {W X Y : O} (a : Q.hom W X) (b : Q.hom X Y) :
    C.m.differential W Y (C.m.ternary a b (U.cycle Y : Q.hom Y Y)) =
      C.m.ternary (C.m.differential W X a) b (U.cycle Y : Q.hom Y Y) +
        C.m.ternary a (C.m.differential X Y b) (U.cycle Y : Q.hom Y Y) := by
  have h := differential_ternary C a b (U.cycle Y : Q.hom Y Y)
  rw [LinearMap.mem_ker.mp (U.cycle Y).property, ternary_zero_right,
    add_zero, hright, hright, double_zero (K := K)] at h
  exact eq_of_sum_zero (K := K) (by simpa only [add_assoc] using h)

/-- The odd endomorphism obtained by inserting two source units into the ternary operation. -/
@[expose]
def duplicateUnit (X Y : O) : Module.End K (Q.hom X Y) :=
  (C.m 3 ![X, X, X, Y]).toLinearMap
    (Fin.cons (U.cycle X : Q.hom X X)
      (Fin.cons (U.cycle X : Q.hom X X) (Fin.snoc (fun j ↦ j.elim0) 0))) 2

/-- Evaluation of the duplicated-unit endomorphism is the corresponding ternary operation. -/
theorem duplicateUnit_apply (X Y : O) (a : Q.hom X Y) :
    duplicateUnit C U X Y a =
      C.m.ternary (U.cycle X : Q.hom X X) (U.cycle X : Q.hom X X) a := by
  calc
    duplicateUnit C U X Y a = (C.m 3 ![X, X, X, Y])
        (Function.update (Fin.cons (U.cycle X : Q.hom X X)
          (Fin.cons (U.cycle X : Q.hom X X) (Fin.snoc (fun j ↦ j.elim0) 0))) 2 a) :=
      MultilinearMap.toLinearMap_apply _ _ _ _
    _ = _ := by
      apply MultilinearMap.congr_arg
      funext j
      fin_cases j <;> rfl

include hleft in
/-- The duplicated-unit endomorphism commutes with the differential. -/
theorem duplicateUnit_chain (X Y : O) :
    C.m.differential X Y ∘ₗ duplicateUnit C U X Y =
      duplicateUnit C U X Y ∘ₗ C.m.differential X Y := by
  ext a
  simp only [LinearMap.comp_apply, duplicateUnit_apply]
  rw [ternary_unit_left_chain C U hleft,
    LinearMap.mem_ker.mp (U.cycle X).property, ternary_zero_middle, zero_add]

/-- Duplicating the even unit shifts the remaining input's parity by one. -/
theorem duplicateUnit_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (duplicateUnit C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p a ha
  rw [duplicateUnit_apply]
  have h := C.respectsGrading 3 ![X, X, X, Y] ![0, 0, p]
    (Fin.cons (U.cycle X : Q.hom X X)
      (Fin.cons (U.cycle X : Q.hom X X) (Fin.snoc (fun j ↦ j.elim0) a))) (by
      intro j
      fin_cases j
      · exact U.even X
      · exact U.even X
      · exact ha)
  have hp : (∑ j : Fin 3, (![0, 0, p] : Fin 3 → ZMod 2) j) +
      (2 - (3 : ℕ) : ZMod 2) = p + 1 := by
    rw [Fin.sum_univ_three]
    change (0 + 0 + p) + (2 - (3 : ℕ) : ZMod 2) = p + 1
    rw [zero_add, zero_add, show (2 - (3 : ℕ) : ZMod 2) = 1 by decide]
  change C.m.ternary (U.cycle X : Q.hom X X) (U.cycle X : Q.hom X X) a ∈
    (Q.grading X Y).piece ((∑ j : Fin 3, (![0, 0, p] : Fin 3 → ZMod 2) j) +
      (2 - (3 : ℕ) : ZMod 2)) at h
  rwa [hp] at h

end JainFirst.AInfinityCategory.Strictify
