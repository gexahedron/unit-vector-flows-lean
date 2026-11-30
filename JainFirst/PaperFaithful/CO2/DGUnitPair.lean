module

public import JainFirst.PaperFaithful.CO2.ContractibleUnits
public import JainFirst.PaperFaithful.CO2.DGTransport
public import JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.PaperFaithful.CO2.ContractibleUnits
import all JainFirst.PaperFaithful.CO2.DGTransport
import all JainFirst.HomotopyUnitFunctorAssembly
import all JainFirst.HomotopyUnitQuiver
import all JainFirst.HomotopyUnitPair
import all JainFirst.ParityDGCategory

/-!
# The full e-plus/f unit-pair construction for parity DG models

The product with the contractible unit category is transported to the exact
`HomotopyUnitExtension.quiver` coordinates. The new strict unit is e-plus and
`d f = e-plus - e`. Inclusion and projection are actual A-infinity functors with
all equations verified. This covers DG local and mirror models; passing a general
cohomologically unital chord category to such a model is a separate strictification.
-/

public noncomputable section

open TauCeti
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} (D : ParityDGCategory Q)

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom HomotopyUnitExtension.quiver
  dgProductQuiver ContractibleUnits.quiver

/-- The shear replaces the formal even coefficient by its chosen old DG unit. -/
def unitPairShear (X Y : O) :
    (HomotopyUnitExtension.quiver D.toAInfinity).hom X Y ≃ₗ[k]
      (dgProductQuiver Q (ContractibleUnits.quiver k O)).hom X Y where
  toFun a := (a.1 + HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y a.2.1, a.2)
  invFun a := (a.1 - HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y a.2.1, a.2)
  left_inv a := by ext <;> simp
  right_inv a := by ext <;> simp
  map_add' a b := by ext <;> simp [map_add]; abel
  map_smul' r a := by ext <;> simp [map_smul, smul_add]

private theorem unitPairShear_grade (X Y : O) (p : ZMod 2)
    (a : (HomotopyUnitExtension.quiver D.toAInfinity).hom X Y) :
    unitPairShear D X Y a ∈
      ((dgProductQuiver Q (ContractibleUnits.quiver k O)).grading X Y).piece p ↔
        a ∈ ((HomotopyUnitExtension.quiver D.toAInfinity).grading X Y).piece p := by
  change (a.1 + HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y a.2.1, a.2) ∈
    ((Q.grading X Y).prod (ContractibleUnits.grading k O X Y)).piece p ↔
      a ∈ (HomotopyUnitPair.grading (Q.grading X Y)).piece p
  simp only [InternalGrading.prod_piece, Submodule.mem_prod, ContractibleUnits.grading,
    HomotopyUnitPair.mem_concentrated_iff, HomotopyUnitPair.mem_grading_iff]
  have hm (hu : p = 0 ∨ a.2.1 = 0) :
      HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y a.2.1 ∈
        (Q.grading X Y).piece p := by
    rcases hu with rfl | hu
    · exact HomotopyUnitExtension.oldUnitMap_even D.toAInfinity D.units X Y a.2.1
    · rw [hu, map_zero]
      exact Submodule.zero_mem _
  constructor
  · rintro ⟨ha, hu, hv⟩
    refine ⟨?_, hu, hv⟩
    simpa only [add_sub_cancel_right] using Submodule.sub_mem _ ha (hm hu)
  · rintro ⟨ha, hu, hv⟩
    exact ⟨Submodule.add_mem _ ha (hm hu), hu, hv⟩

/-- The actual DG structure on the specified e-plus/f quiver. -/
def dgUnitPair : ParityDGCategory (HomotopyUnitExtension.quiver D.toAInfinity) :=
  dgTransport (dgProduct D (ContractibleUnits.dgCategory k O)) (unitPairShear D)
    (unitPairShear_grade D)

/-- Its unary operation is exactly the previously specified unit-pair differential. -/
theorem dgUnitPair_differential (X Y : O) :
    (dgUnitPair D).toAInfinity.m.differential X Y =
      HomotopyUnitExtension.unary D.toAInfinity D.units X Y := by
  have he := HomotopyUnitExtension.oldUnitMap_closed D.toAInfinity D.units X Y
  rw [ParityDGCategory.toAInfinity_differential]
  apply LinearMap.ext
  intro a
  have hz (u : HomotopyUnitExtension.Diagonal (K := k) X Y) :
      D.d X Y (HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y u) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply,
      ParityDGCategory.toAInfinity_differential] using LinearMap.congr_fun he u
  simp [dgUnitPair, dgTransport, dgProduct, unitPairShear, HomotopyUnitExtension.unary,
    HomotopyUnitPair.differential, ContractibleUnits.dgCategory,
    ContractibleUnits.differential, map_add, hz]

/-- The transported strict identity is literally the formal e-plus generator. -/
theorem dgUnitPair_id (X : O) :
    (dgUnitPair D).id X = HomotopyUnitExtension.newUnit D.toAInfinity X := by
  change (D.id X - HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X X (fun _ ↦ 1),
    (fun _ ↦ 1), 0) = _
  rw [HomotopyUnitExtension.oldUnitMap_self]
  simp [ParityDGCategory.units, HomotopyUnitExtension.newUnit, HomotopyUnitPair.unitInclusion]

/-- All strict-unit laws hold for e-plus in this model, including every higher arity. -/
def dgUnitPair_strictUnits : (dgUnitPair D).toAInfinity.StrictUnits := dgStrictUnits _

private theorem unitPairShear_include (X Y : O) (a : Q.hom X Y) :
    unitPairShear D X Y (HomotopyUnitExtension.includeHom D.toAInfinity X Y a) = (a, 0) := by
  simp [unitPairShear, HomotopyUnitExtension.includeHom, HomotopyUnitPair.inclusion]

private theorem unitPairShear_project (X Y : O)
    (a : (HomotopyUnitExtension.quiver D.toAInfinity).hom X Y) :
    (unitPairShear D X Y a).1 =
      HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y a := by
  simp [unitPairShear, HomotopyUnitExtension.projectHom, HomotopyUnitPair.projection]

/-- The old-Hom inclusion commutes with the transported DG differential. -/
theorem dgUnitPair_include_chain (X Y : O) :
    HomotopyUnitExtension.includeHom D.toAInfinity X Y ∘ₗ D.d X Y =
      (dgUnitPair D).d X Y ∘ₗ HomotopyUnitExtension.includeHom D.toAInfinity X Y := by
  apply LinearMap.ext
  intro a
  apply (unitPairShear D X Y).injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, unitPairShear_include]
  rw [dgUnitPair, dgTransport_d, unitPairShear_include]
  rfl

/-- The old-Hom inclusion preserves DG composition. -/
theorem dgUnitPair_include_comp (X Y Z : O) (a : Q.hom X Y) (b : Q.hom Y Z) :
    HomotopyUnitExtension.includeHom D.toAInfinity X Z (D.comp X Y Z a b) =
      (dgUnitPair D).comp X Y Z (HomotopyUnitExtension.includeHom D.toAInfinity X Y a)
        (HomotopyUnitExtension.includeHom D.toAInfinity Y Z b) := by
  apply (unitPairShear D X Z).injective
  rw [unitPairShear_include, dgUnitPair, dgTransport_comp, unitPairShear_include,
    unitPairShear_include, dgProduct_comp]
  simp

/-- Inclusion intertwines every positive-arity operation of the DG source. -/
theorem dgUnitPair_operations (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)) :
    HomotopyUnitExtension.includeHom D.toAInfinity (X 0) (X (Fin.last n))
      (D.toAInfinity.m n X x) =
        (dgUnitPair D).toAInfinity.m n X
          (fun j ↦ HomotopyUnitExtension.includeHom D.toAInfinity _ _ (x j)) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [operation_one, operation_one, D.toAInfinity_differential,
      (dgUnitPair D).toAInfinity_differential]
    exact LinearMap.congr_fun (dgUnitPair_include_chain D _ _) _
  | 2 =>
    rw [operation_two, operation_two, D.toAInfinity_comp, (dgUnitPair D).toAInfinity_comp]
    exact dgUnitPair_include_comp D _ _ _ _ _
  | n + 3 => rw [D.toAInfinity_higher, (dgUnitPair D).toAInfinity_higher]; simp

/-- The old-Hom inclusion preserves parity. -/
theorem dgUnitPair_include_grade (X Y : O) (p : ZMod 2) (a : Q.hom X Y)
    (ha : a ∈ (Q.grading X Y).piece p) :
    HomotopyUnitExtension.includeHom D.toAInfinity X Y a ∈
      ((HomotopyUnitExtension.quiver D.toAInfinity).grading X Y).piece p :=
  HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y) ha

/-- Inclusion is an actual parity A-infinity functor; no higher functor is assumed. -/
@[expose] def dgUnitPair_inclusion : D.toAInfinity.ParityFunctor (dgUnitPair D).toAInfinity :=
  dgStrictFunctor D (dgUnitPair D) (HomotopyUnitExtension.includeHom D.toAInfinity)
    (dgUnitPair_include_chain D) (dgUnitPair_include_comp D)
    (dgUnitPair_include_grade D)

/-- The inclusion functor fixes every object. -/
theorem dgUnitPair_inclusion_obj (X : O) : (dgUnitPair_inclusion D).obj X = X := by
  simp [dgUnitPair_inclusion, dgStrictFunctor, StrictComparison.functor_obj]

/-- The inclusion functor has the literal old-Hom inclusion as its unary component. -/
theorem dgUnitPair_inclusion_first (X Y : O) :
    (dgUnitPair_inclusion D).component.first X Y =
      HomotopyUnitExtension.includeHom D.toAInfinity X Y := by
  unfold dgUnitPair_inclusion
  rw [dgStrictFunctor_first]

/-- Inclusion is a quasi-isomorphism on every Hom, by the explicit unit-pair contraction. -/
theorem dgUnitPair_inclusion_bijective (X Y : O) :
    Function.Bijective ((dgUnitPair_inclusion D).cohomologyMap X Y) := by
  change Function.Bijective (LinearMap.homologyMap
    (HomotopyUnitExtension.includeHom D.toAInfinity X Y)
    (D.toAInfinity.differential_sq X Y) ((dgUnitPair D).toAInfinity.differential_sq X Y)
    (LinearMap.ext ((dgUnitPair_inclusion D).chain X Y)))
  have h := HomotopyUnitPair.cohomologyInclusion_bijective
    (D.toAInfinity.m.differential X Y)
    (HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y)
    (HomotopyUnitExtension.oldUnitMap_closed D.toAInfinity D.units X Y)
    (D.toAInfinity.differential_sq X Y)
  simp only [HomotopyUnitPair.cohomologyInclusion, Function.Bijective,
    LinearMap.homologyMap_injective_iff, LinearMap.homologyMap_surjective_iff] at h
  simpa only [Function.Bijective, LinearMap.homologyMap_injective_iff,
    LinearMap.homologyMap_surjective_iff, dgUnitPair_differential,
    HomotopyUnitExtension.includeHom, HomotopyUnitExtension.unary] using h

/-- Forgetting the unit pair commutes with the DG differential. -/
theorem dgUnitPair_project_chain (X Y : O) :
    HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y ∘ₗ (dgUnitPair D).d X Y =
      D.d X Y ∘ₗ HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y := by
  apply LinearMap.ext
  intro a
  have h := congrArg Prod.fst
    (dgTransport_d (dgProduct D (ContractibleUnits.dgCategory k O))
      (unitPairShear D) (unitPairShear_grade D) X Y a)
  simp only [dgProduct, LinearMap.prodMap_apply] at h
  rw [unitPairShear_project, unitPairShear_project] at h
  simpa only [dgUnitPair, dgProduct, LinearMap.comp_apply] using h

/-- Forgetting the unit pair preserves composition. -/
theorem dgUnitPair_project_comp (X Y Z : O)
    (a : (HomotopyUnitExtension.quiver D.toAInfinity).hom X Y)
    (b : (HomotopyUnitExtension.quiver D.toAInfinity).hom Y Z) :
    HomotopyUnitExtension.projectHom D.toAInfinity D.units X Z ((dgUnitPair D).comp X Y Z a b) =
      D.comp X Y Z (HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y a)
        (HomotopyUnitExtension.projectHom D.toAInfinity D.units Y Z b) := by
  have h := congrArg Prod.fst
    (dgTransport_comp (dgProduct D (ContractibleUnits.dgCategory k O))
      (unitPairShear D) (unitPairShear_grade D) X Y Z a b)
  rw [dgProduct_comp] at h
  rw [unitPairShear_project, unitPairShear_project, unitPairShear_project] at h
  simpa only [dgUnitPair] using h

/-- Projection replaces e-plus by the old unit and kills f in every functor equation. -/
@[expose] def dgUnitPair_projection : (dgUnitPair D).toAInfinity.ParityFunctor D.toAInfinity :=
  dgStrictFunctor (dgUnitPair D) D (HomotopyUnitExtension.projectHom D.toAInfinity D.units)
    (dgUnitPair_project_chain D) (dgUnitPair_project_comp D)
    (fun X Y _ _ ha ↦ HomotopyUnitExtension.projectHom_mem_grade D.toAInfinity D.units X Y ha)

/-- The reverse functor fixes the original objects. -/
theorem dgUnitPair_projection_obj : (dgUnitPair_projection D).obj = id := by
  funext X
  simp [dgUnitPair_projection, dgStrictFunctor, StrictComparison.functor_obj]

/-- The reverse object map evaluates to the same original label. -/
theorem dgUnitPair_projection_obj_apply (X : O) : (dgUnitPair_projection D).obj X = X :=
  congrFun (dgUnitPair_projection_obj D) X

/-- Its unary component is exactly the specified forgetting-unit projection. -/
theorem dgUnitPair_projection_first (X Y : O) :
    HEq ((dgUnitPair_projection D).component.first X Y)
      (HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y) := by
  unfold dgUnitPair_projection
  rw [dgStrictFunctor_first]

/-- The reverse forgetting-unit functor is also a quasi-isomorphism on every Hom. -/
theorem dgUnitPair_projection_bijective (X Y : O) :
    Function.Bijective ((dgUnitPair_projection D).cohomologyMap X Y) := by
  change Function.Bijective (LinearMap.homologyMap
    (HomotopyUnitExtension.projectHom D.toAInfinity D.units X Y)
    ((dgUnitPair D).toAInfinity.differential_sq X Y) (D.toAInfinity.differential_sq X Y)
    (LinearMap.ext ((dgUnitPair_projection D).chain X Y)))
  have h := HomotopyUnitPair.cohomologyProjection_bijective
    (D.toAInfinity.m.differential X Y)
    (HomotopyUnitExtension.oldUnitMap D.toAInfinity D.units X Y)
    (HomotopyUnitExtension.oldUnitMap_closed D.toAInfinity D.units X Y)
    (D.toAInfinity.differential_sq X Y)
  simp only [HomotopyUnitPair.cohomologyProjection, Function.Bijective,
    LinearMap.homologyMap_injective_iff, LinearMap.homologyMap_surjective_iff] at h
  simpa only [Function.Bijective, LinearMap.homologyMap_injective_iff,
    LinearMap.homologyMap_surjective_iff, dgUnitPair_differential,
    HomotopyUnitExtension.projectHom, HomotopyUnitExtension.unary] using h

/-- The strict unit is precisely e-plus, with no unit-class nonvanishing assumption. -/
theorem dgUnitPair_strictUnits_unit (X : O) :
    (dgUnitPair_strictUnits D).unit X = HomotopyUnitExtension.newUnit D.toAInfinity X := by
  rw [dgUnitPair_strictUnits, dgStrictUnits_unit, dgUnitPair_id]

/-- The homotopy generator has the prescribed e-plus-minus-old-unit differential. -/
theorem dgUnitPair_d_f (X : O) :
    (dgUnitPair D).toAInfinity.m.differential X X
      (HomotopyUnitExtension.unitHomotopy D.toAInfinity X) =
        HomotopyUnitExtension.newUnit D.toAInfinity X -
          HomotopyUnitExtension.includeHom D.toAInfinity X X (D.id X) := by
  rw [dgUnitPair_differential, HomotopyUnitExtension.unary_unitHomotopy]
  rfl

end JainFirst.PaperFaithful.CO2
