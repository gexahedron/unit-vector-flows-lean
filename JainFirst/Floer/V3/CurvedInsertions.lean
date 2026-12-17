module

public import JainFirst.Floer.V3.CountFunctor
public import JainFirst.Floer.DiscPotential
public import JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.RelativeEvaluation
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# An explicit chain-level curved-insertion card

The chord route does not infer strict units from cohomological units. The universal
torus curvature is its actual disc potential times a chosen cohomological unit of its
own self-count category. Vanishing of the higher mixed operations on that curvature is
a separate chain-level hypothesis. It must be proved by forgotten-mark geometry or by a
normalized homotopy-unit model and its chain-level comparison, not just by continuation
invariance of cohomology.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V3

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : PositiveRigidFiniteness D)
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)

/-- Positive counts over the completion, without a field assumption on that ring. -/
def ringMonotoneCounts : FloerCountData R O D.Generators :=
  (positiveClassCounts D fR).map (ringWeightSpecialization w)

/-- The weighted positive boundary card over a characteristic-two ring. -/
def RingWeightedBoundary : Prop := (ringMonotoneCounts D fR w).BoundaryIdentity

/-- The universal self-count category, when its equal-potential boundary card is supplied. -/
def ringMonotoneCategory (hdegree : CountParity D fR)
    (hboundary : RingWeightedBoundary D fR w) :
    AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree) where
  toCurvedAInfinityCategory := (ringMonotoneCounts D fR w).toCurvedAInfinityCategory D.degree
    (FloerCountData.respectsParity_map _ _ hdegree) hboundary
  curvature_zero X := by
    classical
    change (ringMonotoneCounts D fR w).operations D.degree 0 ![X] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0, D.Generators ((![X]) i.castSucc) ((![X]) i.succ)) :
        (ringMonotoneCounts D fR w).generatorValue ![X] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      change ringWeightSpecialization w 0 = 0
      exact map_zero _
    simp only [hz, smul_zero, Finset.sum_const_zero]

/-- The class inclusion used to restrict the one common ring character to repeated labels. -/
def pullbackClassMap (j : P → O) : PolygonClass (TopCat.of M) (L ∘ j) →+
    PolygonClass (TopCat.of M) L :=
  (PolygonClass.map (X := TopCat.of M) (Y := TopCat.of M)
    (L ∘ j) L (𝟙 (TopCat.of M)) j (fun _ _ h ↦ h)).hom.toAddMonoidHom

/-- The actual Maslov-two evaluation sum with values in the completion. This counts discs,
not arity-zero Hamiltonian-chord polygons. -/
def ringDiscPotential (T : O) (J : SmoothAlmostComplexStructure I M)
    (μ : DiscClass (L T) → ℤ) (p : L T)
    [Finite (MaslovTwoEvaluationFiber J μ p)] : R :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
  ∑ u : MaslovTwoEvaluationFiber J μ p,
    (↑(Additive.toMul (w ((PolygonClass.disc (X := TopCat.of M) L T).hom u.1.val)) : Rˣ) : R)

/-- Both the actual mixed positive-Stasheff defect and the insertion of the specified
universal curvature vanish. The first clause is independent of the chosen unit cycle.
All inputs are arbitrary cochains, so these are chain-level, not cohomological equations. -/
def CurvedInsertionsVanish (T : O) (j : P → O) (κ : D.Generators T T →₀ R) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → P)
    (a : D.Generators T (j (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ R),
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (ringMonotoneCounts D fR w).operations D.degree
    m.positiveStasheff (Fin.cons T (j ∘ X))
      (Fin.cons (Q.ι T (j (X 0)) a)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i))) = 0 ∧
    m.extend (Fin.cons T (Fin.cons T (j ∘ X)))
      (Fin.cons (Q.ι T T κ) (Fin.cons (Q.ι T (j (X 0)) a)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)))) = 0

/-- The own-count functor card includes the formerly missing curved-insertion equation.
At the root `κ` is fixed to the actual torus potential times its self-count unit cycle. -/
def OwnCountFunctor {k : Type} [Field k] [CharP k 2] [Algebra k R]
    (T : O) (j : P → O) (potential : R)
    (hsquare : ∀ X, MixedScalarSquare D fR w T (j X) potential)
    (C : AInfinityCategory (sourceQuiver D k j))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := k)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D fR w T j potential hsquare X)
    (κ : D.Generators T T →₀ R) : Prop :=
  OwnCountComponents D fR w T j potential hsquare C F hobj ∧
    CurvedInsertionsVanish D fR w T j κ

end JainFirst.Floer.V3
