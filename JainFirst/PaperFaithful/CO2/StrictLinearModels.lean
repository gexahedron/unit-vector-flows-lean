module

public import JainFirst.PaperFaithful.CO2.LinearModels
public import JainFirst.TwistedUnits
import all JainFirst.PaperFaithful.CO2.LinearModels
import all JainFirst.TwistedUnits
import all JainFirst.CurvedAInfinity

/-!
# Strict units under full linear transport and products

These constructions retain arbitrary higher operations. They assume actual strict
units on their source categories; they do not infer strict units from cohomological
unit laws while preserving a possibly acyclic unary complex.
-/

public noncomputable section

open TauCeti
open JainFirst.AInfinityCategory

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v v' w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} {P : ParityLinearQuiver.{u, v', w} k O}

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom dgProductQuiver

variable (C : AInfinityCategory P) (e : ∀ X Y, Q.hom X Y ≃ₗ[k] P.hom X Y)
  (hgrade : ∀ X Y p a, e X Y a ∈ (P.grading X Y).piece p ↔ a ∈ (Q.grading X Y).piece p)

/-- Full linear coordinate transport carries strict units and all their higher laws. -/
def categoryTransport_strictUnits (U : C.StrictUnits) :
    (categoryTransport C e hgrade).StrictUnits where
  unit X := (e X X).symm (U.unit X)
  even X := (hgrade X X 0 _).mp (by simpa using U.even X)
  differential_unit X := by
    rw [categoryTransport_differential]
    simp [U.differential_unit]
  unit_comp X Y a := by
    apply (e X Y).injective
    rw [categoryTransport_comp, LinearEquiv.apply_symm_apply, U.unit_comp]
  comp_unit X Y a := by
    apply (e X Y).injective
    rw [categoryTransport_comp, LinearEquiv.apply_symm_apply, U.comp_unit]
  higher X x p hX hx := by
    let y := fun i ↦ P.ι (X i.castSucc) (X i.succ)
      (e _ _ (Q.π (X i.castSucc) (X i.succ) (x i)))
    have hy : y p = P.ι (X p.castSucc) (X p.castSucc) (U.unit (X p.castSucc)) := by
      dsimp only [y]
      simp only [← hX, hx, Q.π_ι, LinearEquiv.apply_symm_apply]
    have h := U.higher X y p hX hy
    rw [ParityLinearQuiver.Operations.extend_apply] at h ⊢
    simp only [y, P.π_ι] at h
    have hz : C.m _ X (fun i ↦ e _ _ (Q.π _ _ (x i))) = 0 := by
      apply P.inclusion_injective
      simpa only [map_zero] using h
    change Q.ι _ _ (transportedOperations C.m e _ X _) = 0
    rw [transportedOperations, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply]
    rw [hz, map_zero, map_zero]

/-- The transported unit is exactly the inverse image of the source strict unit. -/
theorem categoryTransport_strictUnits_unit (U : C.StrictUnits) (X : O) :
    (categoryTransport_strictUnits C e hgrade U).unit X = (e X X).symm (U.unit X) := rfl

section Product

variable (A : AInfinityCategory Q) (B : AInfinityCategory P)

/-- The unary differential of the full product category is componentwise. -/
theorem categoryProduct_differential (X Y : O) :
    (categoryProduct A B).m.differential X Y =
      (A.m.differential X Y).prodMap (B.m.differential X Y) := by
  apply LinearMap.ext
  intro a
  have h := categoryProduct_m A B 1 ![X, Y] (Fin.snoc (fun i ↦ i.elim0) a)
  simpa only [operation_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    LinearMap.prodMap_apply] using h

/-- The binary composition of the full product category is componentwise. -/
theorem categoryProduct_comp (X Y Z : O)
    (a : (dgProductQuiver Q P).hom X Y) (b : (dgProductQuiver Q P).hom Y Z) :
    (categoryProduct A B).m.comp X Y Z a b =
      (A.m.comp X Y Z a.1 b.1, B.m.comp X Y Z a.2 b.2) := by
  have h := categoryProduct_m A B 2 ![X, Y, Z]
    (Fin.cons a (Fin.snoc (fun i ↦ i.elim0) b))
  simpa only [operation_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] using h

/-- Products of strictly unital full A-infinity categories are strictly unital. -/
def categoryProduct_strictUnits (U : A.StrictUnits) (V : B.StrictUnits) :
    (categoryProduct A B).StrictUnits where
  unit X := (U.unit X, V.unit X)
  even X := by
    change (U.unit X, V.unit X) ∈ ((Q.grading X X).prod (P.grading X X)).piece 0
    simpa only [InternalGrading.prod_piece, Submodule.mem_prod] using
      And.intro (U.even X) (V.even X)
  differential_unit X := by
    rw [categoryProduct_differential]
    exact Prod.ext (U.differential_unit X) (V.differential_unit X)
  unit_comp X Y a := by rw [categoryProduct_comp, U.unit_comp, V.unit_comp]
  comp_unit X Y a := by rw [categoryProduct_comp, U.comp_unit, V.comp_unit]
  higher X x p hX hx := by
    let a := fun i ↦
      ((dgProductQuiver Q P).π (X i.castSucc) (X i.succ) (x i)).1
    let b := fun i ↦
      ((dgProductQuiver Q P).π (X i.castSucc) (X i.succ) (x i)).2
    have ha : Q.ι (X p.castSucc) (X p.succ) (a p) =
        Q.ι (X p.castSucc) (X p.castSucc) (U.unit (X p.castSucc)) := by
      dsimp only [a]
      simp only [← hX, hx, ParityLinearQuiver.π_ι]
    have hb : P.ι (X p.castSucc) (X p.succ) (b p) =
        P.ι (X p.castSucc) (X p.castSucc) (V.unit (X p.castSucc)) := by
      dsimp only [b]
      simp only [← hX, hx, ParityLinearQuiver.π_ι]
    have hA := U.higher X (fun i ↦ Q.ι _ _ (a i)) p hX ha
    have hB := V.higher X (fun i ↦ P.ι _ _ (b i)) p hX hb
    rw [A.m.extend_included] at hA
    rw [B.m.extend_included] at hB
    have hA' : A.m _ X a = 0 := by
      apply Q.inclusion_injective
      simpa only [map_zero] using hA
    have hB' : B.m _ X b = 0 := by
      apply P.inclusion_injective
      simpa only [map_zero] using hB
    rw [ParityLinearQuiver.Operations.extend_apply, categoryProduct_m]
    change (dgProductQuiver Q P).ι _ _ (A.m _ X a, B.m _ X b) = 0
    rw [hA', hB']
    exact map_zero _

/-- The strict identity of the product is the pair of its strict identities. -/
theorem categoryProduct_strictUnits_unit (U : A.StrictUnits) (V : B.StrictUnits) (X : O) :
    (categoryProduct_strictUnits A B U V).unit X = (U.unit X, V.unit X) := rfl

end Product

end JainFirst.PaperFaithful.CO2
