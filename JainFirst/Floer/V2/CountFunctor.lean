module

public import JainFirst.Floer.V2.MixedCounts
public import JainFirst.Floer.V2.Perturbations
public import JainFirst.LocalizedMirrorFunctorHigher
public import JainFirst.MatrixFactorizationDG
import all JainFirst.Floer.V2.MixedCounts
import all JainFirst.MatrixFactorizationDG
import all JainFirst.MatrixFactorization
import all JainFirst.ParityDGCategory

/-!
# The localized functor must use the geometry's own mixed counts

The predicate in this file specifies every matrix entry of every positive-arity functor
component. In particular its unary component is the binary polygon count with the mixed
input first. An independently chosen equivalence of vector spaces is not a witness.

The source labels may decorate a repeated geometric support. In the application `none`
is the universal torus and `some Label.torus` is the critical torus, in one common ambient.
The ring character is the finite-count specialization; rank-one holonomy and the ambient
χ-twist enter through this character, separately from any relative-spin background.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V2

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- The original source cochains use exactly the geometry's generators and degrees. -/
abbrev sourceQuiver (k : Type) [CommRing k] (j : P → O) : ParityLinearQuiver k P :=
  FloerCountData.cochainQuiver (R := k) (fun X Y ↦ D.degree (j X) (j Y))

variable [fG : ∀ X Y, Fintype (D.Generators X Y)]
  [fR : ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
  (potential : R) (hsquare : ∀ X, MixedScalarSquare D w T (j X) potential)

/-- The matrix-factorization family is defined by this datum's mixed unary counts. -/
abbrev ownMixedObjects (X : P) : TauCeti.MatrixFactorization R potential :=
  mixedFactorization D w T (j X) potential (hsquare X)

/-- Transport only the object identifications, without changing any functor component. -/
def ownCountCochain (C : AInfinityCategory (sourceQuiver D k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D w T j potential hsquare X)
    {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))) :
    CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex
      (ownMixedObjects D w T j potential hsquare (X 0))
      (ownMixedObjects D w T j potential hsquare (X (Fin.last n))) := by
  have v := F.component n X (fun i ↦ Finsupp.single (x i) 1)
  rw [hobj (X 0), hobj (X (Fin.last n))] at v
  exact v

/-- The weighted actual `(n+1)`-gon count, with a mixed input prepended. -/
def mixedPolygonCoefficient {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (a : D.Generators T (j (X 0)))
    (z : D.Generators T (j (X (Fin.last n)))) : R :=
  ringWeightSpecialization w
    (D.counts.coeff (n + 1) (Fin.cons T (j ∘ X)) (Fin.cons a x) z)

/-- A closed specification of the mirror components on the actual generator basis.
All four parity blocks are specified in every positive arity. This is an open geometric
presentation card; its target objects and coefficients are not independently variable. -/
def OwnCountFunctor
    {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
    [chordFinite : ∀ X Y, Fintype (D.Generators X Y)]
    [rigidFinite : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
    {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
    (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O) (j : P → O)
    (potential : R) (hsquare : ∀ X, MixedScalarSquare D w T (j X) potential)
    (C : AInfinityCategory (sourceQuiver D k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D w T j potential hsquare X) : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ))),
    let c := ownCountCochain D w T j potential hsquare C F hobj X x
    (∀ (a : MixedGenerator D T (j (X 0)) 0)
      (z : MixedGenerator D T (j (X (Fin.last n))) 0),
      (show MixedGenerator D T (j (X (Fin.last n))) 0 →₀ R from
        c.1.1.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient D w T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator D T (j (X 0)) 1)
      (z : MixedGenerator D T (j (X (Fin.last n))) 1),
      (show MixedGenerator D T (j (X (Fin.last n))) 1 →₀ R from
        c.1.2.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient D w T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator D T (j (X 0)) 0)
      (z : MixedGenerator D T (j (X (Fin.last n))) 1),
      (show MixedGenerator D T (j (X (Fin.last n))) 1 →₀ R from
        c.2.1.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient D w T j X x a.val z.val) ∧
    (∀ (a : MixedGenerator D T (j (X 0)) 1)
      (z : MixedGenerator D T (j (X (Fin.last n))) 0),
      (show MixedGenerator D T (j (X (Fin.last n))) 0 →₀ R from
        c.2.2.hom (Finsupp.single a 1)) z = mixedPolygonCoefficient D w T j X x a.val z.val)

end JainFirst.Floer.V2
