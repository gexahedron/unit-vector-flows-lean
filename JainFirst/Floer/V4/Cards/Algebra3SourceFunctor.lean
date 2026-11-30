module

public import JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
public import JainFirst.Floer.V4.Cards.Algebra2CountEquations
public import JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V4.Cards.Algebra2CountEquations
import all JainFirst.Floer.V4.Cards.Algebra2SourceCoefficients
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.CountFunctor
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# Own-count functors for the literal source category

The actual source pullback counts satisfy coefficient compatibility as soon as the
characters agree on source classes. In the V4.1 graph root this agreement is the first
clause of `PinnedWeights`. Thus the root's own-count functor follows from the honest
mixed Stasheff and scalar-square cards, with no separate source-coefficient premise.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (j : P → O)

/-- Pullback chord finiteness uses precisely the given ambient chord instances. -/
local instance pullbackChordFintype (X Y : P) :
    Fintype ((V2.pullbackGeometry D j).Generators X Y) := inferInstanceAs
      (Fintype (D.Generators (j X) (j Y)))

variable (fSource : V3.PositiveRigidFiniteness (V2.pullbackGeometry D j))
  (w₀ : PolygonClass (TopCat.of M) (L ∘ j) →+ Additive kˣ)
  (hdegree : V3.CountParity (V2.pullbackGeometry D j) fSource)
  (hboundary : V3.WeightedBoundary (V2.pullbackGeometry D j) fSource w₀)

/-- The literal pullback category has exactly the source coefficients in the mixed counts.
The only coefficient hypothesis is equality of characters on source classes. -/
theorem sourceCoefficientCompatibility_pullback
    (hw : ∀ B, Additive.toMul (w (V3.pullbackClassMap j B)) =
      Units.map (algebraMap k R).toMonoidHom (Additive.toMul (w₀ B))) :
    SourceCoefficientCompatibility D fR w j
      (V3.monotoneCategory (V2.pullbackGeometry D j) fSource w₀ hdegree hboundary) := by
  intro n _ X x z
  change algebraMap k R
    ((V3.monotoneCounts (V2.pullbackGeometry D j) fSource w₀).operations
      (V2.pullbackGeometry D j).degree n X (fun i ↦ Finsupp.single (x i) 1) z) = _
  rw [FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  change algebraMap k R (FloerCountData.weightSpecialization w₀
    ((V3.positiveClassCounts (V2.pullbackGeometry D j) fSource).coeff n X x z)) = _
  rw [← source_weight_specialization (R := R) w j w₀ hw,
    positiveClassCounts_pullback D j X x z fR fSource]
  rfl

/-- Honest mixed equations construct the own-count functor for the actual pullback category.
No source-coefficient compatibility or matrix component equations are assumed. -/
theorem exists_ownCountFunctor_of_pullback
    (hw : ∀ B, Additive.toMul (w (V3.pullbackClassMap j B)) =
      Units.map (algebraMap k R).toMonoidHom (Additive.toMul (w₀ B)))
    (T : O) (potential : R)
    (hsquare : ∀ X, V3.MixedScalarSquare D fR w T (j X) potential)
    (hparity : V3.CountParity D fR) (hpositive : MixedPositiveStasheff D fR w T j) :
    let C := V3.monotoneCategory (V2.pullbackGeometry D j) fSource w₀ hdegree hboundary
    ∃ (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
        (w := potential)).toAInfinity)
      (hobj : ∀ X, F.obj X = V3.ownMixedObjects D fR w T j potential hsquare X),
      OwnCountFunctor D fR w T j potential hsquare C F hobj :=
  exists_ownCountFunctor_of_honestEquations D fR w T j potential hsquare _ hparity
    (sourceCoefficientCompatibility_pullback D fR w j fSource w₀ hdegree hboundary hw)
    hpositive

end JainFirst.Floer.V4.AlgebraFunctor
