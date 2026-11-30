module

public import JainFirst.PaperFaithful.CO2.StrictLinearModels
public import JainFirst.PaperFaithful.CO2.ContractibleUnits
public import JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.PaperFaithful.CO2.StrictLinearModels
import all JainFirst.PaperFaithful.CO2.LinearModels
import all JainFirst.PaperFaithful.CO2.ContractibleUnits
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.HomotopyUnitQuiver
import all JainFirst.HomotopyUnitPair

/-!
# The e-plus/f model for strictly unital full A-infinity categories

No higher operation is discarded. The product with the contractible unit category
is transported to the literal existing unit-pair quiver. Its strict identity is
e-plus, its unary differential is the prescribed one, and inclusion and forgetting
are actual functors. Constructing an initial strict model from merely cohomological
unit laws is a separate obligation, with zero unit classes handled explicitly.
-/

public noncomputable section

open TauCeti
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} (C : AInfinityCategory Q) (U : C.StrictUnits)

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom HomotopyUnitExtension.quiver
  dgProductQuiver ContractibleUnits.quiver

/-- The shear from the prescribed unit-pair coordinates to the product coordinates. -/
def strictUnitPairShear (X Y : O) :
    (HomotopyUnitExtension.quiver C).hom X Y ≃ₗ[k]
      (dgProductQuiver Q (ContractibleUnits.quiver k O)).hom X Y where
  toFun a := (a.1 + HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X Y a.2.1,
    a.2)
  invFun a := (a.1 - HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X Y a.2.1,
    a.2)
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_add' a b := by ext <;> simp [map_add]; abel
  map_smul' r a := by ext <;> simp [map_smul, smul_add]

/-- The actual shear preserves every parity piece. -/
theorem strictUnitPairShear_grade (X Y : O) (p : ZMod 2)
    (a : (HomotopyUnitExtension.quiver C).hom X Y) :
    strictUnitPairShear C U X Y a ∈
      ((dgProductQuiver Q (ContractibleUnits.quiver k O)).grading X Y).piece p ↔
        a ∈ ((HomotopyUnitExtension.quiver C).grading X Y).piece p := by
  change (a.1 + HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X Y a.2.1,
    a.2) ∈ ((Q.grading X Y).prod (ContractibleUnits.grading k O X Y)).piece p ↔
      a ∈ (HomotopyUnitPair.grading (Q.grading X Y)).piece p
  simp only [InternalGrading.prod_piece, Submodule.mem_prod, ContractibleUnits.grading,
    HomotopyUnitPair.mem_concentrated_iff, HomotopyUnitPair.mem_grading_iff]
  have hm (hu : p = 0 ∨ a.2.1 = 0) :
      HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X Y a.2.1 ∈
        (Q.grading X Y).piece p := by
    rcases hu with rfl | hu
    · exact HomotopyUnitExtension.oldUnitMap_even C U.toCohomologicalUnits X Y a.2.1
    · rw [hu, map_zero]
      exact Submodule.zero_mem _
  constructor
  · rintro ⟨ha, hu, hv⟩
    refine ⟨?_, hu, hv⟩
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ ha (hm hu)
  · rintro ⟨ha, hu, hv⟩
    exact ⟨Submodule.add_mem _ ha (hm hu), hu, hv⟩

/-- The full A-infinity unit-pair category, including its original higher operations. -/
def strictUnitPair : AInfinityCategory (HomotopyUnitExtension.quiver C) :=
  categoryTransport (categoryProduct C (ContractibleUnits.dgCategory k O).toAInfinity)
    (strictUnitPairShear C U) (strictUnitPairShear_grade C U)

/-- Its unary operation is exactly the integrated homotopy-unit differential. -/
theorem strictUnitPair_differential (X Y : O) :
    (strictUnitPair C U).m.differential X Y =
      HomotopyUnitExtension.unary C U.toCohomologicalUnits X Y := by
  rw [strictUnitPair, categoryTransport_differential, categoryProduct_differential,
    ParityDGCategory.toAInfinity_differential]
  apply LinearMap.ext
  intro a
  have he := HomotopyUnitExtension.oldUnitMap_closed C U.toCohomologicalUnits X Y
  have hz (s : HomotopyUnitExtension.Diagonal (K := k) X Y) :
      C.m.differential X Y
        (HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X Y s) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun he s
  simp [strictUnitPairShear, HomotopyUnitExtension.unary, HomotopyUnitPair.differential,
    ContractibleUnits.dgCategory, ContractibleUnits.differential, map_add, hz]

/-- The transported strict identity satisfies every strict-unit law. -/
def strictUnitPair_units : (strictUnitPair C U).StrictUnits :=
  categoryTransport_strictUnits _ (strictUnitPairShear C U) (strictUnitPairShear_grade C U)
    (categoryProduct_strictUnits C _ U (dgStrictUnits (ContractibleUnits.dgCategory k O)))

/-- The strict identity is the literal e-plus generator. -/
theorem strictUnitPair_units_unit (X : O) :
    (strictUnitPair_units C U).unit X = HomotopyUnitExtension.newUnit C X := by
  change (U.unit X - HomotopyUnitExtension.oldUnitMap C U.toCohomologicalUnits X X
    (fun _ ↦ 1), (fun _ ↦ 1), 0) = _
  rw [HomotopyUnitExtension.oldUnitMap_self]
  simp [HomotopyUnitExtension.newUnit, HomotopyUnitPair.unitInclusion]

/-- The shear sends the original Hom inclusion to the first product summand. -/
theorem strictUnitPairShear_include (X Y : O) (a : Q.hom X Y) :
    strictUnitPairShear C U X Y (HomotopyUnitExtension.includeHom C X Y a) = (a, 0) := by
  simp [strictUnitPairShear, HomotopyUnitExtension.includeHom, HomotopyUnitPair.inclusion]

/-- The first product coordinate is exactly the forgetting-unit map. -/
theorem strictUnitPairShear_project (X Y : O)
    (a : (HomotopyUnitExtension.quiver C).hom X Y) :
    (strictUnitPairShear C U X Y a).1 =
      HomotopyUnitExtension.projectHom C U.toCohomologicalUnits X Y a := by
  simp [strictUnitPairShear, HomotopyUnitExtension.projectHom, HomotopyUnitPair.projection]

/-- Inclusion preserves every original positive-arity operation. -/
theorem strictUnitPair_include_operations (n : ℕ) (hn : 0 < n)
    (X : Fin (n + 1) → O) (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    HomotopyUnitExtension.includeHom C _ _ (C.m n X x) =
      (strictUnitPair C U).m n X (fun i ↦ HomotopyUnitExtension.includeHom C _ _ (x i)) := by
  apply (strictUnitPairShear C U _ _).injective
  rw [strictUnitPairShear_include]
  change _ = strictUnitPairShear C U _ _ (transportedOperations _ _ n X _)
  rw [transportedOperations_map, categoryProduct_m]
  simp only [strictUnitPairShear_include, Prod.fst_zero, Prod.snd_zero]
  congr 1
  exact ((ContractibleUnits.dgCategory k O).toAInfinity.m n X).map_coord_zero
    ⟨0, hn⟩ rfl

/-- Forgetting preserves all operations, including nonzero higher operations. -/
theorem strictUnitPair_project_operations (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, (HomotopyUnitExtension.quiver C).hom (X i.castSucc) (X i.succ)) :
    HomotopyUnitExtension.projectHom C U.toCohomologicalUnits _ _
      ((strictUnitPair C U).m n X x) =
        C.m n X (fun i ↦ HomotopyUnitExtension.projectHom C U.toCohomologicalUnits _ _
          (x i)) := by
  have h := congrArg Prod.fst
    (transportedOperations_map (categoryProduct C _).m (strictUnitPairShear C U) n X x)
  rw [categoryProduct_m] at h
  simpa only [strictUnitPair, categoryTransport_m, strictUnitPairShear_project] using h

/-- Inclusion is a full parity functor, with zero higher functor components. -/
@[expose] def strictUnitPair_inclusion : C.ParityFunctor (strictUnitPair C U) :=
  StrictComparison.functor C _ (HomotopyUnitExtension.includeHom C)
    (strictUnitPair_include_operations C U)
    (fun X Y _ _ ha ↦ HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y) ha)

/-- Forgetting the formal unit and homotopy is a full reverse parity functor. -/
@[expose] def strictUnitPair_projection : (strictUnitPair C U).ParityFunctor C :=
  StrictComparison.functor _ C (HomotopyUnitExtension.projectHom C U.toCohomologicalUnits)
    (fun n _ X x ↦ strictUnitPair_project_operations C U n X x)
    (fun X Y _ _ ha ↦
      HomotopyUnitExtension.projectHom_mem_grade C U.toCohomologicalUnits X Y ha)

/-- The homotopy generator has the exact e-plus-minus-old-unit differential. -/
theorem strictUnitPair_d_f (X : O) :
    (strictUnitPair C U).m.differential X X (HomotopyUnitExtension.unitHomotopy C X) =
      HomotopyUnitExtension.newUnit C X -
        HomotopyUnitExtension.includeHom C X X (U.unit X) := by
  rw [strictUnitPair_differential, HomotopyUnitExtension.unary_unitHomotopy]
  rfl

end JainFirst.PaperFaithful.CO2
