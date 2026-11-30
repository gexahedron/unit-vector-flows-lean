module

public import JainFirst.TorusSplitGenerationTransfer
public import JainFirst.BarCohomologicalRealization

/-! # Retracts and their mixed cohomology corner (§3.2) -/

@[expose] public noncomputable section
open CategoryTheory TauCeti
namespace JainFirst

section Retracts
variable {B : Type*} [Category B] [Preadditive B] {P X : B} (r : Retract P X)

omit [Preadditive B] in
/-- The projection belongs to the endomorphism ring of the existing finite twist. -/
theorem retract_projection_idempotent : (r.r ≫ r.i) ≫ (r.r ≫ r.i) = r.r ≫ r.i := by
  simp [Category.assoc]

theorem retract_projection_ne_zero [Nontrivial (P ⟶ P)] : r.r ≫ r.i ≠ 0 := by
  intro h
  have hid : 𝟙 P = 0 := calc
    𝟙 P = r.i ≫ (r.r ≫ r.i) ≫ r.r := by simp
    _ = 0 := by simp [h]
  obtain ⟨a, ha⟩ := exists_ne (0 : P ⟶ P)
  apply ha
  calc a = 𝟙 P ≫ a := (Category.id_comp a).symm
       _ = 0 := by simp [hid]
end Retracts

namespace AInfinityCategory
universe u v
variable {k : Type} {O : Type u} [Field k] [CharP k 2] {Q : ParityLinearQuiver.{u,v,0} k O}
  (C : AInfinityCategory Q) (U : C.CohomologicalUnits)
  {P X R Y : C.CohomologyCategory U}

/-- The projection acts on total Hom, including its odd summand. -/
def cornerMap {X Y : O} (e : C.HomCohomology X X) (f : C.HomCohomology Y Y) :
    Module.End k (C.HomCohomology X Y) :=
  ((C.cohomologyComp X Y Y).flip f).comp (C.cohomologyComp X X Y e)

/-- Compressing a nonzero projected class between the finite twists gives a
nonzero class between the original objects, in the same total Hom complex. -/
theorem nontrivial_of_retract_corner (a : Retract P X) (b : Retract R Y)
    (h : ∃ c, C.cornerMap
      (show C.HomCohomologyZero X.obj X.obj from a.r ≫ a.i).val
      (show C.HomCohomologyZero Y.obj Y.obj from b.r ≫ b.i).val c ≠ 0) :
    Nontrivial (C.HomCohomology P.obj R.obj) := by
  obtain ⟨c, hc⟩ := h
  let i := (show C.HomCohomologyZero P.obj X.obj from a.i).val
  let p := (show C.HomCohomologyZero X.obj P.obj from a.r).val
  let j := (show C.HomCohomologyZero R.obj Y.obj from b.i).val
  let q := (show C.HomCohomologyZero Y.obj R.obj from b.r).val
  let v := C.cohomologyComp _ _ _ i (C.cohomologyComp _ _ _ c q)
  refine nontrivial_of_ne v 0 fun hv => hc ?_
  unfold cornerMap
  rw [C.cohomologyCategory_comp, C.cohomologyCategory_comp]
  change C.cohomologyComp _ _ _ (C.cohomologyComp _ _ _ (C.cohomologyComp _ _ _ p i) c)
    (C.cohomologyComp _ _ _ q j) = 0
  have he : C.cohomologyComp _ _ _ (C.cohomologyComp _ _ _ (C.cohomologyComp _ _ _ p i) c)
      (C.cohomologyComp _ _ _ q j) = C.cohomologyComp _ _ _ p (C.cohomologyComp _ _ _ v j) := by
    simp only [v, C.cohomologyComp_assoc]
  rw [he, hv, (C.cohomologyComp _ _ _).map_zero, LinearMap.zero_apply, map_zero]

end AInfinityCategory
end JainFirst
