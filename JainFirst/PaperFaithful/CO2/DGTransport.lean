module

public import JainFirst.PaperFaithful.CO2.DGUnits
public import JainFirst.ParityStrictFunctor
public import TauCeti.Algebra.Module.GradedModule.Prod
import all JainFirst.PaperFaithful.CO2.DGUnits
import all JainFirst.ParityDGCategory
import all JainFirst.ParityStrictFunctor
import all JainFirst.CurvedAInfinity

/-!
# Products and coordinate transport of parity DG models

All differential, composition, grading and unit laws are verified. A compatible
family of chain and composition maps gives an actual parity A-infinity functor,
with zero higher components.
-/

public noncomputable section

open TauCeti

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

universe u v v' w

variable {k : Type w} [CommRing k] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} {P : ParityLinearQuiver.{u, v', w} k O}

/-- Componentwise Hom modules and parity grading. -/
@[expose] def dgProductQuiver (Q : ParityLinearQuiver.{u, v, w} k O)
    (P : ParityLinearQuiver.{u, v', w} k O) : ParityLinearQuiver k O :=
  ParityLinearQuiver.ofHom
    (fun X Y ↦ ModuleCat.of k (Q.hom X Y × P.hom X Y))
    (fun X Y ↦ (Q.grading X Y).prod (P.grading X Y))

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom dgProductQuiver

private def dgProductComp (D : ParityDGCategory Q) (E : ParityDGCategory P) (X Y Z : O) :
    (dgProductQuiver Q P).hom X Y →ₗ[k] (dgProductQuiver Q P).hom Y Z →ₗ[k]
      (dgProductQuiver Q P).hom X Z :=
  (((D.comp X Y Z).compl₁₂ (LinearMap.fst _ _ _) (LinearMap.fst _ _ _)).compr₂
    (LinearMap.inl _ _ _)) +
  (((E.comp X Y Z).compl₁₂ (LinearMap.snd _ _ _) (LinearMap.snd _ _ _)).compr₂
    (LinearMap.inr _ _ _))

private theorem dgProductComp_apply (D : ParityDGCategory Q) (E : ParityDGCategory P)
    (X Y Z : O) (a : (dgProductQuiver Q P).hom X Y)
    (b : (dgProductQuiver Q P).hom Y Z) :
    dgProductComp D E X Y Z a b = (D.comp X Y Z a.1 b.1, E.comp X Y Z a.2 b.2) := by
  simp [dgProductComp]

/-- The direct product DG category, including its strict identity. -/
def dgProduct (D : ParityDGCategory Q) (E : ParityDGCategory P) :
    ParityDGCategory (dgProductQuiver Q P) where
  d X Y := (D.d X Y).prodMap (E.d X Y)
  d_grade X Y {p} {a} ha := by
    simp only [dgProductQuiver, ParityLinearQuiver.ofHom, InternalGrading.prod_piece,
      Submodule.mem_prod] at ha ⊢
    obtain ⟨ha, hb⟩ := ha
    exact ⟨D.d_grade X Y ha, E.d_grade X Y hb⟩
  d_sq X Y a := by ext <;> simp [D.d_sq, E.d_sq]
  comp := dgProductComp D E
  comp_grade X Y Z {p} {q} {a} {b} ha hb := by
    rw [dgProductComp_apply]
    simp only [dgProductQuiver, ParityLinearQuiver.ofHom, InternalGrading.prod_piece,
      Submodule.mem_prod] at ha hb ⊢
    exact ⟨D.comp_grade X Y Z ha.1 hb.1, E.comp_grade X Y Z ha.2 hb.2⟩
  leibniz X Y Z a b := by
    change ((D.d X Z).prodMap (E.d X Z)) (dgProductComp D E X Y Z a b) =
      dgProductComp D E X Y Z (((D.d X Y).prodMap (E.d X Y)) a) b +
        dgProductComp D E X Y Z a (((D.d Y Z).prodMap (E.d Y Z)) b)
    apply Prod.ext
    · simpa [dgProductComp] using D.leibniz X Y Z a.1 b.1
    · simpa [dgProductComp] using E.leibniz X Y Z a.2 b.2
  assoc W X Y Z a b c := by
    change dgProductComp D E W Y Z (dgProductComp D E W X Y a b) c =
      dgProductComp D E W X Z a (dgProductComp D E X Y Z b c)
    apply Prod.ext
    · simpa [dgProductComp] using D.assoc W X Y Z a.1 b.1 c.1
    · simpa [dgProductComp] using E.assoc W X Y Z a.2 b.2 c.2
  id X := (D.id X, E.id X)
  id_grade X := by
    simp only [dgProductQuiver, ParityLinearQuiver.ofHom, InternalGrading.prod_piece,
      Submodule.mem_prod]
    exact ⟨D.id_grade X, E.id_grade X⟩
  d_id X := by ext <;> simp [D.d_id, E.d_id]
  id_comp X Y a := by
    change dgProductComp D E X X Y (D.id X, E.id X) a = a
    simp [dgProductComp, D.id_comp, E.id_comp]
  comp_id X Y a := by
    change dgProductComp D E X Y Y a (D.id Y, E.id Y) = a
    simp [dgProductComp, D.comp_id, E.comp_id]

/-- Product composition is literally componentwise composition. -/
theorem dgProduct_comp (D : ParityDGCategory Q) (E : ParityDGCategory P)
    (X Y Z : O) (a : (dgProductQuiver Q P).hom X Y)
    (b : (dgProductQuiver Q P).hom Y Z) :
    (dgProduct D E).comp X Y Z a b = (D.comp X Y Z a.1 b.1, E.comp X Y Z a.2 b.2) :=
  dgProductComp_apply D E X Y Z a b

variable (E : ParityDGCategory P) (e : ∀ X Y, Q.hom X Y ≃ₗ[k] P.hom X Y)
  (hgrade : ∀ X Y p a, e X Y a ∈ (P.grading X Y).piece p ↔ a ∈ (Q.grading X Y).piece p)

/-- Pull back a DG structure through actual even linear coordinate equivalences. -/
def dgTransport : ParityDGCategory Q where
  d X Y := (e X Y).symm.toLinearMap ∘ₗ E.d X Y ∘ₗ (e X Y).toLinearMap
  d_grade X Y {p} {a} ha := by
    apply (hgrade X Y (p + 1) _).mp
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
      E.d_grade X Y ((hgrade X Y p a).mpr ha)
  d_sq X Y a := by simp [E.d_sq]
  comp X Y Z := ((E.comp X Y Z).compl₁₂ (e X Y).toLinearMap
    (e Y Z).toLinearMap).compr₂ (e X Z).symm.toLinearMap
  comp_grade X Y Z {p} {q} {a} {b} ha hb := by
    apply (hgrade X Z (p + q) _).mp
    simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using
      E.comp_grade X Y Z ((hgrade X Y p a).mpr ha) ((hgrade Y Z q b).mpr hb)
  leibniz X Y Z a b := by
    apply (e X Z).injective
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_add]
    exact E.leibniz X Y Z _ _
  assoc W X Y Z a b c := by
    apply (e W Z).injective
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact E.assoc W X Y Z _ _ _
  id X := (e X X).symm (E.id X)
  id_grade X := (hgrade X X 0 _).mp (by simpa using E.id_grade X)
  d_id X := by simp [E.d_id]
  id_comp X Y a := by simp [E.id_comp]
  comp_id X Y a := by simp [E.comp_id]

/-- The transported differential commutes with the actual coordinate equivalence. -/
theorem dgTransport_d (X Y : O) (a : Q.hom X Y) :
    e X Y ((dgTransport E e hgrade).d X Y a) = E.d X Y (e X Y a) := by
  simp [dgTransport]

/-- The transported composition commutes with the actual coordinate equivalence. -/
theorem dgTransport_comp (X Y Z : O) (a : Q.hom X Y) (b : Q.hom Y Z) :
    e X Z ((dgTransport E e hgrade).comp X Y Z a b) =
      E.comp X Y Z (e X Y a) (e Y Z b) := by
  simp [dgTransport]

/-- An arbitrary unary path operation is its differential on the unique input. -/
theorem operation_one (m : Q.Operations) (X : Fin 2 → O)
    (x : ∀ i : Fin 1, Q.hom (X i.castSucc) (X i.succ)) :
    m 1 X x = m.differential (X 0) (X 1) (x 0) := by
  obtain ⟨A, B, rfl⟩ : ∃ A B, X = ![A, B] :=
    ⟨X 0, X 1, by ext i; fin_cases i <;> rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ParityLinearQuiver.Operations.differential]
  change m 1 ![A, B] x = ((m 1 ![A, B]).curryRight (fun i ↦ i.elim0)) (x 0)
  rw [MultilinearMap.curryRight_apply]
  apply MultilinearMap.congr_arg
  funext i
  fin_cases i
  rfl

/-- An arbitrary binary path operation is its curried composition on the two inputs. -/
theorem operation_two (m : Q.Operations) (X : Fin 3 → O)
    (x : ∀ i : Fin 2, Q.hom (X i.castSucc) (X i.succ)) :
    m 2 X x = m.comp (X 0) (X 1) (X 2) (x 0) (x 1) := by
  obtain ⟨A, B, C, rfl⟩ : ∃ A B C, X = ![A, B, C] :=
    ⟨X 0, X 1, X 2, by ext i; fin_cases i <;> rfl⟩
  unfold ParityLinearQuiver.Operations.comp
  change m 2 ![A, B, C] x =
    ((m 2 ![A, B, C]).curryLeft (x 0)).curryRight (fun i ↦ i.elim0) (x 1)
  rw [MultilinearMap.curryRight_apply, MultilinearMap.curryLeft_apply]
  apply MultilinearMap.congr_arg
  funext i
  fin_cases i <;> rfl

variable [CharP k 2]

/-- A DG chain/composition map supplies all parity A-infinity functor equations. -/
@[expose] def dgStrictFunctor (D : ParityDGCategory Q) (E : ParityDGCategory P)
    (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y)
    (hd : ∀ X Y, f X Y ∘ₗ D.d X Y = E.d X Y ∘ₗ f X Y)
    (hc : ∀ X Y Z a b, f X Z (D.comp X Y Z a b) = E.comp X Y Z (f X Y a) (f Y Z b))
    (hg : ∀ X Y p a, a ∈ (Q.grading X Y).piece p →
      f X Y a ∈ (P.grading X Y).piece p) : D.toAInfinity.ParityFunctor E.toAInfinity := by
  apply AInfinityCategory.StrictComparison.functor D.toAInfinity E.toAInfinity f ?_ hg
  intro n hn X x
  match n with
  | 0 => omega
  | 1 =>
    rw [operation_one, operation_one, D.toAInfinity_differential,
      E.toAInfinity_differential]
    exact LinearMap.congr_fun (hd _ _) _
  | 2 =>
    rw [operation_two, operation_two, D.toAInfinity_comp, E.toAInfinity_comp]
    exact hc _ _ _ _ _
  | n + 3 => rw [D.toAInfinity_higher, E.toAInfinity_higher]; simp

/-- The strict comparison has the prescribed unary map on every Hom. -/
theorem dgStrictFunctor_first (D : ParityDGCategory Q) (E : ParityDGCategory P)
    (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y)
    (hd : ∀ X Y, f X Y ∘ₗ D.d X Y = E.d X Y ∘ₗ f X Y)
    (hc : ∀ X Y Z a b, f X Z (D.comp X Y Z a b) = E.comp X Y Z (f X Y a) (f Y Z b))
    (hg : ∀ X Y p a, a ∈ (Q.grading X Y).piece p →
      f X Y a ∈ (P.grading X Y).piece p) (X Y : O) :
    (dgStrictFunctor D E f hd hc hg).component.first X Y = f X Y := by
  simp [dgStrictFunctor, AInfinityCategory.StrictComparison.functor_first]

end JainFirst.PaperFaithful.CO2
