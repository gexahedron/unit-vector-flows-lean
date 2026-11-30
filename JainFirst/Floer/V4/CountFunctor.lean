module

public import JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CountFunctor

/-!
# The positive mixed equation

These are the ordinary positive Stasheff equations with one mixed input. No curvature
cochain is inserted and no cohomological unit is required to be a strict chord unit.
The scalar strip equation remains `V3.MixedScalarSquare`; it constructs the mixed matrix
factorizations directly. The higher components are pinned by `V3.OwnCountComponents`.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)

/-- The honest mixed positive equation, on arbitrary cochains and with a source input. -/
def MixedPositiveStasheff (T : O) (j : P → O) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → P)
    (a : D.Generators T (j (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ R),
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (V3.ringMonotoneCounts D fR w).operations D.degree
    m.positiveStasheff (Fin.cons T (j ∘ X))
      (Fin.cons (Q.ι T (j (X 0)) a)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i))) = 0

/-- Every component is the specified actual polygon count, and its mixed equation holds.
There is no `κ` parameter and no assertion about higher operations on a chord unit. -/
def OwnCountFunctor {k : Type} [Field k] [CharP k 2] [Algebra k R]
    (T : O) (j : P → O) (potential : R)
    (hsquare : ∀ X, V3.MixedScalarSquare D fR w T (j X) potential)
    (C : AInfinityCategory (V3.sourceQuiver D k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR w T j potential hsquare X) : Prop :=
  V3.OwnCountComponents D fR w T j potential hsquare C F hobj ∧
    MixedPositiveStasheff D fR w T j

end JainFirst.Floer.V4
