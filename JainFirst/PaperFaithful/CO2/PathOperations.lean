module

public import JainFirst.CurvedAInfinity
import all JainFirst.CurvedAInfinity

/-!
# Intrinsic pathwise Stasheff sums and linear coordinate changes

The ambient presentation of a parity quiver does not affect its Stasheff equations.
This module expresses the sum in its actual output Hom and proves naturality under
families of linear Hom maps. In particular, linear coordinate transport and products
do not require a new nonlinear bar comparison.
-/

public noncomputable section

open TauCeti
open scoped BigOperators

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v v' w

variable {k : Type w} [CommRing k] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} k O} {P : ParityLinearQuiver.{u, v', w} k O}

private theorem output_project (Q : ParityLinearQuiver k O) {p q : O × O}
    (h : p = q) (a : Q.hom p.1 p.2) :
    Q.ι q.1 q.2 (Q.π q.1 q.2 (Q.ι p.1 p.2 a)) = Q.ι p.1 p.2 a := by
  subst q
  rw [Q.π_ι]

private theorem output_map (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y)
    {p q : O × O} (h : p = q) (a : Q.hom p.1 p.2) :
    f q.1 q.2 (Q.π q.1 q.2 (Q.ι p.1 p.2 a)) =
      P.π q.1 q.2 (P.ι p.1 p.2 (f p.1 p.2 a)) := by
  subst q
  rw [Q.π_ι, P.π_ι]

private theorem insertion_included (m : Q.Operations) {n : ℕ}
    (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    m.insertion X b (fun i ↦ Q.ι _ _ (x i)) =
      Q.ι (b.outerPath X 0) (b.outerPath X (Fin.last b.outerArity))
        (m b.outerArity (b.outerPath X)
          (b.replaceTuple (H := fun X Y ↦ Q.hom X Y) X x
            (m b.length (b.innerPath X)
              (b.innerTuple (H := fun X Y ↦ Q.hom X Y) X x)))) := by
  rw [ParityLinearQuiver.Operations.insertion_apply]
  rw [← b.map_innerTuple (H := fun X Y ↦ Q.hom X Y) X
    (fun X Y a ↦ Q.ι X Y a) x, m.extend_included]
  rw [← b.map_replaceTuple (H := fun X Y ↦ Q.hom X Y) X
    (fun X Y a ↦ Q.ι X Y a) x, m.extend_included]

/-- The output-Hom value of a single path insertion, without the ambient inclusion. -/
def pathInsertion (m : Q.Operations) {n : ℕ} (X : Fin (n + 1) → O)
    (b : AInfinityBlock n) (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    Q.hom (X 0) (X (Fin.last n)) :=
  Q.π _ _ (m.insertion X b (fun i ↦ Q.ι _ _ (x i)))

/-- Each insertion lies in the original output Hom, also for nullary blocks. -/
theorem inclusion_pathInsertion (m : Q.Operations) {n : ℕ} (X : Fin (n + 1) → O)
    (b : AInfinityBlock n) (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    Q.ι _ _ (pathInsertion m X b x) = m.insertion X b (fun i ↦ Q.ι _ _ (x i)) := by
  rw [pathInsertion, insertion_included]
  exact output_project Q (b.outer_endpoints X) _

/-- Stasheff vanishing is equivalent to vanishing of the sum in the actual output Hom. -/
theorem stasheff_eq_zero_iff (m : Q.Operations) (n : ℕ) (X : Fin (n + 1) → O) :
    m.stasheff X = 0 ↔ ∀ x, ∑ b : AInfinityBlock n, pathInsertion m X b x = 0 := by
  classical
  constructor
  · intro h x
    have h' := congrArg (fun z ↦ Q.π (X 0) (X (Fin.last n)) z)
      (DFunLike.congr_fun h x)
    simpa only [ParityLinearQuiver.Operations.stasheff_apply, map_sum, zero_apply,
      map_zero, pathInsertion] using h'
  · intro h
    apply MultilinearMap.ext
    intro x
    have h' := congrArg (Q.ι (X 0) (X (Fin.last n))) (h x)
    simpa only [map_sum, inclusion_pathInsertion, map_zero,
      ParityLinearQuiver.Operations.stasheff_apply, zero_apply] using h'

private theorem map_innerTuple (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y) {n : ℕ}
    (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    (fun i ↦ f _ _ (b.innerTuple (H := fun X Y ↦ Q.hom X Y) X x i)) =
      b.innerTuple (H := fun X Y ↦ P.hom X Y) X (fun i ↦ f _ _ (x i)) := by
  funext i
  apply P.inclusion_injective
  exact congrFun ((b.map_innerTuple X (fun X Y a ↦ P.ι X Y (f X Y a)) x).trans
    (b.map_innerTuple (H := fun X Y ↦ P.hom X Y) X
      (fun X Y a ↦ P.ι X Y a) (fun i ↦ f _ _ (x i))).symm) i

private theorem map_replaceTuple (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y) {n : ℕ}
    (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ))
    (y : Q.hom (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    (fun i ↦ f _ _ (b.replaceTuple (H := fun X Y ↦ Q.hom X Y) X x y i)) =
      b.replaceTuple (H := fun X Y ↦ P.hom X Y) X (fun i ↦ f _ _ (x i)) (f _ _ y) := by
  funext i
  apply P.inclusion_injective
  exact congrFun ((b.map_replaceTuple X (fun X Y a ↦ P.ι X Y (f X Y a)) x y).trans
    (b.map_replaceTuple (H := fun X Y ↦ P.hom X Y) X
      (fun X Y a ↦ P.ι X Y a) (fun i ↦ f _ _ (x i)) (f _ _ y)).symm) i

/-- A family intertwining operations intertwines every inserted path operation. -/
theorem pathInsertion_natural (m : Q.Operations) (m' : P.Operations)
    (f : ∀ X Y, Q.hom X Y →ₗ[k] P.hom X Y)
    (hop : ∀ n X x, f (X 0) (X (Fin.last n)) (m n X x) =
      m' n X (fun i ↦ f _ _ (x i)))
    {n : ℕ} (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    f _ _ (pathInsertion m X b x) = pathInsertion m' X b (fun i ↦ f _ _ (x i)) := by
  simp only [pathInsertion, insertion_included]
  rw [output_map f (b.outer_endpoints X), hop, map_replaceTuple,
    hop, map_innerTuple]

variable [CharP k 2]

/-- Intrinsic Stasheff sums of an actual category vanish. -/
theorem pathInsertion_sum (C : AInfinityCategory Q) (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    ∑ b : AInfinityBlock n, pathInsertion C.m X b x = 0 :=
  (stasheff_eq_zero_iff C.m n X).mp (C.stasheff n X) x

end JainFirst.PaperFaithful.CO2
