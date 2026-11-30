module

public import JainFirst.Floer.V5.Cards.AlgebraCountEvaluation
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V5.Cards.AlgebraCountEvaluation
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.LinearAlgebra.Multilinear.Basic
import all Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Source coefficient compatibility for an arbitrary basis

Adapted from `JainFirst.Floer.V4.Cards.Algebra2SourceCoefficients`.

This adapts the V4 count algebra to an arbitrary finite generator basis. No
Hamiltonian-generator geometry or unit identity is used. The generic V4 positive-equation
constructor and matrix evaluation theorems are reused.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open JainFirst.Floer.V4.AlgebraFunctor

namespace JainFirst.Floer.V5.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {O P : Type} (H : O → O → Type)
  (degree : ∀ X Y, H X Y → ZMod 2) [∀ X Y, Fintype (H X Y)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (counts : FloerCountData R O H) (j : P → O)
  (C : AInfinityCategory (sourceQuiver H degree k j))

omit [CharP k 2] [CharP R 2] in
private theorem scalarLift_apply {G : Type*} (a : G →₀ k) (z : G) :
    scalarLift (k := k) (R := R) a z = algebraMap k R (a z) := rfl

/-- Read a source operation in the specified free generator modules. This only unfolds the
source quiver and does not change the operation or its coefficients. -/
def sourceOperation (n : ℕ) (X : Fin (n + 1) → P) :
    MultilinearMap (RingHom.id k)
      (fun i : Fin n ↦ H (j (X i.castSucc)) (j (X i.succ)) →₀ k)
      (H (j (X 0)) (j (X (Fin.last n))) →₀ k) :=
  C.m n X

/-- Every source operation has the same coefficients as the restricted ring-valued counts.
This condition concerns only source polygons and includes the given algebra map. -/
def SourceCoefficientCompatibility : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)))
    (z : H (j (X 0)) (j (X (Fin.last n)))),
    algebraMap k R (sourceOperation H degree j C n X (fun i ↦ Finsupp.single (x i) 1) z) =
      counts.coeff n (j ∘ X) x z

omit [CharP R 2] in
/-- Source coefficient compatibility is equivalent to compatibility on arbitrary cochains. -/
theorem sourceCoefficientCompatibility_iff : SourceCoefficientCompatibility H degree counts j C ↔
    ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → P)
      (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)) →₀ k),
      scalarLift (sourceOperation H degree j C n X x) =
        counts.operations degree n
        (j ∘ X) (fun i ↦ scalarLift (x i)) := by
  constructor
  · intro h n hn X x
    let mr : MultilinearMap (RingHom.id R)
        (fun i : Fin n ↦ H (j (X i.castSucc)) (j (X i.succ)) →₀ R)
        (H (j (X 0)) (j (X (Fin.last n))) →₀ R) :=
      counts.operations degree n (j ∘ X)
    have he : (scalarLift (k := k) (R := R)).compMultilinearMap
        (sourceOperation H degree j C n X) =
        (mr.restrictScalars k).compLinearMap (fun _ ↦ scalarLift) := by
      apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
      intro y
      ext z
      simp only [mr, LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne,
        MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
        scalarLift_single, scalarLift_apply]
      have hm : mr (fun i ↦ Finsupp.single (y i) 1) =
          counts.generatorValue (j ∘ X) y :=
        counts.operations_on_generators degree (j ∘ X) y
      have hc := (congrArg (fun a : H (j (X 0))
        (j (X (Fin.last n))) →₀ R ↦ a z) hm).trans
          (counts.generatorValue_apply (j ∘ X) y z)
      exact (h n hn X y z).trans hc.symm
    exact DFunLike.congr_fun he x
  · intro h n hn X x z
    have he := congrArg (fun a ↦ a z) (h n hn X (fun i ↦ Finsupp.single (x i) 1))
    simp only [scalarLift_single, FloerCountData.operations_on_generators,
      scalarLift_apply] at he
    exact he.trans (counts.generatorValue_apply (j ∘ X) x z)

end JainFirst.Floer.V5.AlgebraFunctor
