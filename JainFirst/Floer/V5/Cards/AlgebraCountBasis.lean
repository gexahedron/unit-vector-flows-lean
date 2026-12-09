module

public import JainFirst.Floer.V5.Counts
public import JainFirst.Floer.V4.Cards.Algebra2CountEquations
import all JainFirst.Floer.V4.Cards.Algebra2CountEquations
import all JainFirst.Floer.V4.Cards.AlgebraFunctorMatrices
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.FloerCountData
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory

/-!
# A generator-independent interface for the V4 count algebra

These are the existing finite-free mixed matrices and four-block component specifications,
with the count table supplied directly. This allows the V4 positive-equation proof to apply
also to the V5 Morse/intersection basis. All equations are explicit hypotheses; the data
contain no theorem fields and no unit is selected.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5.AlgebraFunctor

variable {O P : Type} (H : O → O → Type) (degree : ∀ X Y, H X Y → ZMod 2)
  [∀ X Y, Fintype (H X Y)] {R : Type} [CommRing R] [CharP R 2]
  (counts : FloerCountData R O H)

/-- The source retains the given generators and their parity. -/
abbrev sourceQuiver (k : Type) [CommRing k] (j : P → O) : ParityLinearQuiver k P :=
  FloerCountData.cochainQuiver (R := k) (fun X Y ↦ degree (j X) (j Y))

/-- A mixed generator of one specified parity. -/
abbrev MixedGenerator (T P : O) (p : ZMod 2) := {x : H T P // degree T P x = p}

/-- The actual weighted unary count between two mixed generators. -/
def mixedUnaryCoefficient (T P : O) (x z : H T P) : R :=
  (counts.coeff 1 ![T, P]
    (Fin.snoc (α := fun i : Fin 1 ↦
      H ((![T, P]) i.castSucc) ((![T, P]) i.succ)) (fun i ↦ i.elim0) x) z)

/-- The matrix obtained by extending the actual unary counts on the generator basis. -/
def mixedDifferential (T P : O) (p q : ZMod 2) :
    (MixedGenerator H degree T P p →₀ R) →ₗ[R] (MixedGenerator H degree T P q →₀ R) := by
  classical
  exact Finsupp.linearCombination R fun x ↦
    ∑ z : MixedGenerator H degree T P q,
      mixedUnaryCoefficient H counts T P x.val z.val • Finsupp.single z 1

/-- The scalar strip identity for the actual mixed unary counts. Its proof comes from the
strip boundary with disc bubbles; it is not a unit identity for the binary generator counts. -/
def MixedScalarSquare (T P : O) (potential : R) : Prop :=
  (mixedDifferential H degree counts T P 1 0).comp (mixedDifferential H degree counts T P 0 1) =
      potential • LinearMap.id ∧
    (mixedDifferential H degree counts T P 0 1).comp (mixedDifferential H degree counts T P 1 0) =
      potential • LinearMap.id

/-- The finite free representative with its differential defined by this geometry's own
mixed counts. The only additional premise is the displayed scalar-square equation. -/
def mixedFactorization (T P : O) (potential : R)
    (hsquare : MixedScalarSquare H degree counts T P potential) :
    TauCeti.MatrixFactorization R potential :=
  ⟨{ X₀ := FGModuleCat.of R (MixedGenerator H degree T P 0 →₀ R)
     X₁ := FGModuleCat.of R (MixedGenerator H degree T P 1 →₀ R)
     d₀ := FGModuleCat.ofHom (mixedDifferential H degree counts T P 0 1)
     d₁ := FGModuleCat.ofHom (mixedDifferential H degree counts T P 1 0)
     d₀_comp_d₁ := by
       apply FGModuleCat.hom_ext
       exact hsquare.1
     d₁_comp_d₀ := by
       apply FGModuleCat.hom_ext
       exact hsquare.2 },
    inferInstance, inferInstance⟩


variable {k : Type} [Field k] [CharP k 2] [Algebra k R]
  (T : O) (j : P → O) (potential : R)
  (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)

/-- The matrix-factorization family is defined by this datum's mixed unary counts. -/
abbrev ownMixedObjects (X : P) : TauCeti.MatrixFactorization R potential :=
  mixedFactorization H degree counts T (j X) potential (hsquare X)

/-- Transport only the object identifications, without changing any functor component. -/
def ownCountCochain (C : AInfinityCategory (sourceQuiver H degree k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects H degree counts T j potential hsquare X)
    {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))) :
    CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex
      (ownMixedObjects H degree counts T j potential hsquare (X 0))
      (ownMixedObjects H degree counts T j potential hsquare (X (Fin.last n))) := by
  have v := F.component n X (fun i ↦ Finsupp.single (x i) 1)
  rw [hobj (X 0), hobj (X (Fin.last n))] at v
  exact v

/-- The weighted actual `(n+1)`-gon count, with a mixed input prepended. -/
def mixedPolygonCoefficient {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ)))
    (a : H T (j (X 0)))
    (z : H T (j (X (Fin.last n)))) : R :=
  (counts.coeff (n + 1) (Fin.cons T (j ∘ X)) (Fin.cons a x) z)

/-- A closed specification of the mirror components on the actual generator basis.
All four parity blocks are specified in every positive arity. This is an open geometric
presentation card; its target objects and coefficients are not independently variable. -/
def OwnCountComponents
    (C : AInfinityCategory (sourceQuiver H degree k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects H degree counts T j potential hsquare X) : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, H (j (X i.castSucc)) (j (X i.succ))),
    let v := ownCountCochain H degree counts T j potential hsquare C F hobj X x
    (∀ (a : MixedGenerator H degree T (j (X 0)) 0)
      (z : MixedGenerator H degree T (j (X (Fin.last n))) 0),
      (show MixedGenerator H degree T (j (X (Fin.last n))) 0 →₀ R from
        v.1.1.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient H counts T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator H degree T (j (X 0)) 1)
      (z : MixedGenerator H degree T (j (X (Fin.last n))) 1),
      (show MixedGenerator H degree T (j (X (Fin.last n))) 1 →₀ R from
        v.1.2.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient H counts T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator H degree T (j (X 0)) 0)
      (z : MixedGenerator H degree T (j (X (Fin.last n))) 1),
      (show MixedGenerator H degree T (j (X (Fin.last n))) 1 →₀ R from
        v.2.1.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient H counts T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator H degree T (j (X 0)) 1)
      (z : MixedGenerator H degree T (j (X (Fin.last n))) 0),
      (show MixedGenerator H degree T (j (X (Fin.last n))) 0 →₀ R from
        v.2.2.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient H counts T j X x a.val z.val)


/-- The honest mixed positive equation, on arbitrary cochains and with a source input. -/
def MixedPositiveStasheff (T : O) (j : P → O) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → P)
    (a : H T (j (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), H (j (X i.castSucc)) (j (X i.succ)) →₀ R),
    let Q := FloerCountData.cochainQuiver (R := R) degree
    let m := counts.operations degree
    m.positiveStasheff (Fin.cons T (j ∘ X))
      (Fin.cons (Q.ι T (j (X 0)) a)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i))) = 0

/-- Every component is the specified actual polygon count, and its mixed equation holds.
There is no `κ` parameter and no assertion about higher operations on a generator unit. -/
def OwnCountFunctor
    (T : O) (j : P → O) (potential : R)
    (hsquare : ∀ X, MixedScalarSquare H degree counts T (j X) potential)
    (C : AInfinityCategory (sourceQuiver H degree k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects H degree counts T j potential hsquare X) : Prop :=
  OwnCountComponents H degree counts T j potential hsquare C F hobj ∧
    MixedPositiveStasheff H degree counts T j


end JainFirst.Floer.V5.AlgebraFunctor
