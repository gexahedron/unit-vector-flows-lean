module

public import JainFirst.PaperFaithful.CO2.PathOperations
public import JainFirst.PaperFaithful.CO2.DGTransport
import all JainFirst.PaperFaithful.CO2.PathOperations
import all JainFirst.PaperFaithful.CO2.DGTransport
import all JainFirst.CurvedAInfinity

/-!
# Linear transport and products of full parity A-infinity categories

Every arity is retained. Stasheff follows from the intrinsic path sums, rather than
an assumption that the higher operations vanish. These constructions will supply the
e-plus/f model for an already strictly unital category with arbitrary higher products.
-/

public noncomputable section

open TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v v' w

variable {k : Type w} [CommRing k] [CharP k 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} {P : ParityLinearQuiver.{u, v', w} k O}

set_option allowUnsafeReducibility true in
attribute [local reducible] ParityLinearQuiver.ofHom dgProductQuiver

/-- Pull back all path operations by the specified linear Hom equivalences. -/
@[expose] def transportedOperations (m : P.Operations)
    (e : ∀ X Y, Q.hom X Y ≃ₗ[k] P.hom X Y) :
    Q.Operations := fun n X ↦
  (e (X 0) (X (Fin.last n))).symm.toLinearMap.compMultilinearMap
    ((m n X).compLinearMap fun i ↦ (e (X i.castSucc) (X i.succ)).toLinearMap)

omit [CharP k 2] in
/-- The transported operations satisfy the exact coordinate equation in every arity. -/
theorem transportedOperations_map (m : P.Operations)
    (e : ∀ X Y, Q.hom X Y ≃ₗ[k] P.hom X Y) (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    e _ _ (transportedOperations m e n X x) = m n X (fun i ↦ e _ _ (x i)) := by
  simp [transportedOperations]

variable (C : AInfinityCategory P) (e : ∀ X Y, Q.hom X Y ≃ₗ[k] P.hom X Y)
  (hgrade : ∀ X Y p a, e X Y a ∈ (P.grading X Y).piece p ↔ a ∈ (Q.grading X Y).piece p)

/-- Linear change of Hom coordinates transports an actual category, in all arities. -/
@[expose] def categoryTransport : AInfinityCategory Q where
  m := transportedOperations C.m e
  respectsGrading n X p x hx := by
    apply (hgrade _ _ _ _).mp
    rw [transportedOperations_map]
    exact C.respectsGrading n X p _ (fun i ↦ (hgrade _ _ _ _).mpr (hx i))
  stasheff n X := by
    apply (stasheff_eq_zero_iff _ n X).mpr
    intro x
    apply (e _ _).injective
    rw [map_sum, map_zero]
    calc
      _ = ∑ b : AInfinityBlock n, pathInsertion C.m X b (fun i ↦ e _ _ (x i)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact pathInsertion_natural _ C.m (fun X Y ↦ (e X Y).toLinearMap)
          (transportedOperations_map C.m e) X b x
      _ = 0 := pathInsertion_sum C n X _
  curvature_zero X := by
    rw [ParityLinearQuiver.Operations.curvature, transportedOperations]
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply]
    have hx : (fun i : Fin 0 ↦
        e (![X] i.castSucc) (![X] i.succ) (Fin.elim0 i)) = (fun i ↦ i.elim0) :=
      Subsingleton.elim _ _
    rw [hx]
    change (e X X).symm (C.m.curvature X) = 0
    rw [C.curvature_zero, map_zero]

/-- The category's operations are precisely the specified coordinate pullback. -/
theorem categoryTransport_m (n : ℕ) (X : Fin (n + 1) → O) :
    (categoryTransport C e hgrade).m n X = transportedOperations C.m e n X := rfl

/-- The forward coordinate comparison is an actual parity A-infinity functor. -/
def categoryTransport_forward : (categoryTransport C e hgrade).ParityFunctor C :=
  StrictComparison.functor _ C (fun X Y ↦ (e X Y).toLinearMap)
    (fun n _ X x ↦ transportedOperations_map C.m e n X x)
    (fun X Y p a ha ↦ (hgrade X Y p a).mpr ha)

/-- The reverse coordinate comparison is also an actual parity functor. -/
def categoryTransport_reverse : C.ParityFunctor (categoryTransport C e hgrade) :=
  StrictComparison.functor C _ (fun X Y ↦ (e X Y).symm.toLinearMap)
    (fun n _ X x ↦ by
      change (e _ _).symm (C.m n X x) = transportedOperations C.m e n X _
      apply (e _ _).injective
      rw [LinearEquiv.apply_symm_apply]
      rw [transportedOperations_map]
      congr 1
      funext i
      exact ((e _ _).apply_symm_apply (x i)).symm)
    (fun X Y p a ha ↦ (hgrade X Y p _).mp (by simpa using ha))

/-- Linear coordinate transport conjugates the actual unary differential. -/
theorem categoryTransport_differential (X Y : O) :
    (categoryTransport C e hgrade).m.differential X Y =
      (e X Y).symm.toLinearMap ∘ₗ C.m.differential X Y ∘ₗ (e X Y).toLinearMap := by
  apply LinearMap.ext
  intro a
  apply (e X Y).injective
  change e X Y ((categoryTransport C e hgrade).m.differential X Y a) =
    e X Y ((e X Y).symm (C.m.differential X Y (e X Y a)))
  rw [LinearEquiv.apply_symm_apply]
  have h := transportedOperations_map C.m e 1 ![X, Y] (Fin.snoc (fun i ↦ i.elim0) a)
  simpa only [← categoryTransport_m C e hgrade, operation_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Linear coordinate transport conjugates the actual binary composition. -/
theorem categoryTransport_comp (X Y Z : O) (a : Q.hom X Y) (b : Q.hom Y Z) :
    e X Z ((categoryTransport C e hgrade).m.comp X Y Z a b) =
      C.m.comp X Y Z (e X Y a) (e Y Z b) := by
  have h := transportedOperations_map C.m e 2 ![X, Y, Z]
    (Fin.cons a (Fin.snoc (fun i ↦ i.elim0) b))
  simpa only [← categoryTransport_m C e hgrade, operation_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h

section Product

variable (A : AInfinityCategory Q) (B : AInfinityCategory P)

/-- Componentwise higher operations on the product Hom quiver. -/
@[expose] def productOperations : (dgProductQuiver Q P).Operations := fun n X ↦
  ((A.m n X).compLinearMap fun _ ↦ LinearMap.fst _ _ _).prod
    ((B.m n X).compLinearMap fun _ ↦ LinearMap.snd _ _ _)

/-- Every higher operation in the product is componentwise. -/
theorem productOperations_apply (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, (dgProductQuiver Q P).hom (X i.castSucc) (X i.succ)) :
    productOperations A B n X x = (A.m n X (fun i ↦ (x i).1),
      B.m n X (fun i ↦ (x i).2)) := rfl

/-- The product of arbitrary parity A-infinity categories, retaining all higher maps. -/
@[expose] def categoryProduct : AInfinityCategory (dgProductQuiver Q P) where
  m := productOperations A B
  respectsGrading n X p x hx := by
    change (A.m n X (fun i ↦ (x i).1), B.m n X (fun i ↦ (x i).2)) ∈
      ((Q.grading _ _).prod (P.grading _ _)).piece _
    simp only [InternalGrading.prod_piece, Submodule.mem_prod] at hx ⊢
    exact ⟨A.respectsGrading n X p _ (fun i ↦ (hx i).1),
      B.respectsGrading n X p _ (fun i ↦ (hx i).2)⟩
  stasheff n X := by
    apply (stasheff_eq_zero_iff _ n X).mpr
    intro x
    apply Prod.ext
    · change (LinearMap.fst k _ _) (∑ b, pathInsertion (productOperations A B) X b x) = 0
      rw [map_sum]
      calc
        _ = ∑ b : AInfinityBlock n, pathInsertion A.m X b (fun i ↦ (x i).1) := by
          apply Finset.sum_congr rfl
          intro b _
          exact pathInsertion_natural (productOperations A B) A.m
            (fun _ _ ↦ LinearMap.fst k _ _) (fun _ _ _ ↦ rfl) X b x
        _ = 0 := pathInsertion_sum A n X _
    · change (LinearMap.snd k _ _) (∑ b, pathInsertion (productOperations A B) X b x) = 0
      rw [map_sum]
      calc
        _ = ∑ b : AInfinityBlock n, pathInsertion B.m X b (fun i ↦ (x i).2) := by
          apply Finset.sum_congr rfl
          intro b _
          exact pathInsertion_natural (productOperations A B) B.m
            (fun _ _ ↦ LinearMap.snd k _ _) (fun _ _ _ ↦ rfl) X b x
        _ = 0 := pathInsertion_sum B n X _
  curvature_zero X := by
    rw [ParityLinearQuiver.Operations.curvature, productOperations_apply]
    apply Prod.ext
    · exact (congrArg (A.m 0 ![X]) (Subsingleton.elim _ _)).trans (A.curvature_zero X)
    · exact (congrArg (B.m 0 ![X]) (Subsingleton.elim _ _)).trans (B.curvature_zero X)

/-- Every operation of the product category has the literal componentwise formula. -/
theorem categoryProduct_m (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, (dgProductQuiver Q P).hom (X i.castSucc) (X i.succ)) :
    (categoryProduct A B).m n X x = (A.m n X (fun i ↦ (x i).1),
      B.m n X (fun i ↦ (x i).2)) := rfl

end Product

end JainFirst.PaperFaithful.CO2
