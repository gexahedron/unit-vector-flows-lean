module

public import JainFirst.HomotopyUnitPair
public import JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.HomotopyUnitPair
import all JainFirst.AInfinityCohomology
import all JainFirst.CurvedAInfinity

/-!
# The parity quiver and unary operation of the e⁺/f extension

The objects are unchanged. At an equal pair of objects we adjoin an even formal
unit and an odd homotopy generator; at unequal objects the new summands vanish.
The unary operation and projection are the split unit-pair construction. They
give a cohomology isomorphism on every Hom and preserve finite-dimensionality.

This file constructs a differential quiver. It does not equip it with higher
A∞ operations. In particular cohomological units are not treated as strict old
units when specifying mixed operations.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] JainFirst.ParityLinearQuiver.ofHom

universe u v w

namespace JainFirst.AInfinityCategory.HomotopyUnitExtension

open HomotopyUnitPair

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

/-- The diagonal coefficient module: one scalar for equal objects, zero for unequal objects. -/
abbrev Diagonal (X Y : O) := PLift (X = Y) → K

/-- The linear family of old unit cochains, supported on the diagonal. -/
def oldUnitMap (X Y : O) : Diagonal (K := K) X Y →ₗ[K] Q.hom X Y := by
  classical
  exact ∑ h : PLift (X = Y), (LinearMap.proj h).smulRight (by
    obtain ⟨h⟩ := h
    subst Y
    exact (U.cycle X : Q.hom X X))

/-- On the diagonal, the old-unit map is scalar multiplication by the chosen unit. -/
theorem oldUnitMap_self (X : O) (a : Diagonal (K := K) X X) :
    oldUnitMap C U X X a = a ⟨rfl⟩ • (U.cycle X : Q.hom X X) := by
  classical
  simp only [oldUnitMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  apply Finset.sum_eq_single (⟨rfl⟩ : PLift (X = X))
  · intro b hb hne
    exact (hne (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Every old-unit value is a closed cochain. -/
theorem oldUnitMap_closed (X Y : O) : C.m.differential X Y ∘ₗ oldUnitMap C U X Y = 0 := by
  classical
  apply LinearMap.ext
  intro a
  simp only [LinearMap.comp_apply, oldUnitMap, LinearMap.sum_apply, map_sum,
    LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro h hh
  obtain ⟨h⟩ := h
  subst Y
  rw [map_smul, LinearMap.mem_ker.mp (U.cycle X).property, smul_zero]

/-- Every old-unit value is even. -/
theorem oldUnitMap_even (X Y : O) (a : Diagonal (K := K) X Y) :
    oldUnitMap C U X Y a ∈ (Q.grading X Y).piece 0 := by
  classical
  simp only [oldUnitMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]
  apply Submodule.sum_mem
  intro h hh
  obtain ⟨h⟩ := h
  subst Y
  exact Submodule.smul_mem _ _ (U.even X)

/-- The e⁺/f extension of the Hom quiver, on the same objects as the original category. -/
def quiver (_C : AInfinityCategory Q) : ParityLinearQuiver.{u, max v w, w} K O :=
  ParityLinearQuiver.ofHom
    (fun X Y ↦ ModuleCat.of K (Carrier (Q.hom X Y) (Diagonal (K := K) X Y)))
    (fun X Y ↦ grading (Q.grading X Y))

set_option allowUnsafeReducibility true in
attribute [local reducible] quiver

/-- The unary operation on the extended Hom modules. -/
def unary (X Y : O) : Module.End K ((quiver C).hom X Y) :=
  differential (C.m.differential X Y) (oldUnitMap C U X Y)

/-- The old Hom complex includes into the extended Hom complex. -/
def includeHom (X Y : O) : Q.hom X Y →ₗ[K] (quiver C).hom X Y := inclusion

/-- The reverse comparison replaces the new unit by the old unit and kills `f`. -/
def projectHom (X Y : O) : (quiver C).hom X Y →ₗ[K] Q.hom X Y :=
  projection (oldUnitMap C U X Y)

/-- The formal strict-unit cochain at an object. -/
def newUnit (X : O) : (quiver C).hom X X := unitInclusion (R := K) (fun _ ↦ 1)

/-- The homotopy-unit cochain at an object. -/
def unitHomotopy (X : O) : (quiver C).hom X X :=
  homotopyInclusion (R := K) (fun _ ↦ 1)

/-- The extended unary operation squares to zero on every Hom. -/
theorem unary_sq (X Y : O) : unary C U X Y ∘ₗ unary C U X Y = 0 :=
  HomotopyUnitPair.differential_sq _ _ (oldUnitMap_closed C U X Y)
    (C.differential_sq X Y)

/-- The formal strict-unit cochain is even. -/
theorem newUnit_even (X : O) : newUnit C X ∈ ((quiver C).grading X X).piece 0 :=
  unitInclusion_mem_grade (Q.grading X X) _

/-- The unit homotopy cochain is odd. -/
theorem unitHomotopy_odd (X : O) :
    unitHomotopy C X ∈ ((quiver C).grading X X).piece 1 :=
  homotopyInclusion_mem_grade (Q.grading X X) _

/-- The new strict-unit cochain is closed for the unary operation. -/
theorem unary_newUnit (X : O) : unary C U X X (newUnit C X) = 0 :=
  differential_unitInclusion _ _ _

/-- The defining e⁺/f differential, with the FK0.4 sign convention. -/
theorem unary_unitHomotopy (X : O) :
    unary C U X X (unitHomotopy C X) =
      newUnit C X - includeHom C X X (U.cycle X) := by
  rw [unary, unitHomotopy, differential_homotopyInclusion]
  change newUnit C X - inclusion (R := K) (oldUnitMap C U X X (fun _ ↦ 1)) = _
  rw [oldUnitMap_self, one_smul]
  rfl

/-- The unary operation is odd for the extended parity grading. -/
theorem unary_mem_grade (X Y : O) {p : ZMod 2} {a : (quiver C).hom X Y}
    (ha : a ∈ ((quiver C).grading X Y).piece p) :
    unary C U X Y a ∈ ((quiver C).grading X Y).piece (p + 1) :=
  differential_mem_grade _ _ (Q.grading X Y)
    (fun _ _ h ↦ C.differential_mem_grade X Y h) (oldUnitMap_even C U X Y) ha

/-- The Hom projection preserves parity. -/
theorem projectHom_mem_grade (X Y : O) {p : ZMod 2} {a : (quiver C).hom X Y}
    (ha : a ∈ ((quiver C).grading X Y).piece p) :
    projectHom C U X Y a ∈ (Q.grading X Y).piece p :=
  projection_mem_grade _ (Q.grading X Y) (oldUnitMap_even C U X Y) ha

/-- The explicit special contraction on every extended Hom complex. -/
def homContraction (X Y : O) : TauCeti.LinearSpecialContraction (unary C U X Y)
    (C.m.differential X Y) :=
  contraction _ _ (oldUnitMap_closed C U X Y)

/-- The Hom cohomology equivalence given by the explicit projection. -/
def homCohomologyEquiv (X Y : O) :
    (unary C U X Y).homology (unary_sq C U X Y) ≃ₗ[K] C.HomCohomology X Y :=
  cohomologyEquiv _ _ (oldUnitMap_closed C U X Y) (C.differential_sq X Y)

/-- The Hom projection sends the formal unit to the chosen old unit cochain. -/
theorem projectHom_newUnit (X : O) :
    projectHom C U X X (newUnit C X) = (U.cycle X : Q.hom X X) := by
  change (0 : Q.hom X X) + oldUnitMap C U X X (fun _ ↦ 1) = _
  rw [oldUnitMap_self, one_smul, zero_add]

/-- The formal unit as a cycle of the extended differential module. -/
def newUnitCycle (X : O) : LinearMap.ker (unary C U X X) :=
  ⟨newUnit C X, LinearMap.mem_ker.mpr (unary_newUnit C U X)⟩

/-- The included old unit as a cycle of the extended differential module. -/
def oldUnitCycle (X : O) : LinearMap.ker (unary C U X X) :=
  ⟨includeHom C X X (U.cycle X), LinearMap.mem_ker.mpr (by
    change unary C U X X ((homContraction C U X X).incl (U.cycle X)) = 0
    rw [(homContraction C U X X).dM_incl_apply,
      LinearMap.mem_ker.mp (U.cycle X).property, map_zero])⟩

/-- The new and old units determine the same class, with the explicit primitive `f`. -/
theorem newUnitClass_eq_oldUnitClass (X : O) :
    (unary C U X X).homologyπ (unary_sq C U X X) (newUnitCycle C U X) =
      (unary C U X X).homologyπ (unary_sq C U X X) (oldUnitCycle C U X) := by
  rw [LinearMap.homologyπ_apply, LinearMap.homologyπ_apply, Submodule.Quotient.eq,
    LinearMap.mem_boundariesInKer]
  exact ⟨unitHomotopy C X, unary_unitHomotopy C U X⟩

/-- The Hom cohomology equivalence identifies the new unit class with the original one. -/
theorem homCohomologyEquiv_newUnit (X : O) :
    homCohomologyEquiv C U X X
        ((unary C U X X).homologyπ (unary_sq C U X X) (newUnitCycle C U X)) =
      C.cohomologyClass X X (U.cycle X) := by
  change LinearMap.homologyMap (projectHom C U X X) _ _ _
    ((unary C U X X).homologyπ (unary_sq C U X X) (newUnitCycle C U X)) = _
  rw [LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
  simp only [cohomologyClass, LinearMap.homologyπ_apply, newUnitCycle]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (projectHom_newUnit C U X)

/-- The extension preserves finite-dimensionality of each Hom module. -/
instance homFinite (X Y : O) [Module.Finite K (Q.hom X Y)] :
    Module.Finite K ((quiver C).hom X Y) := by
  classical
  exact HomotopyUnitPair.finite

end JainFirst.AInfinityCategory.HomotopyUnitExtension
