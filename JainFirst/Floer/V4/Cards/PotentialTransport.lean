module

public import JainFirst.Floer.V4.Cards.PotentialCounts
public import JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.CurvedInsertions

/-!
# Disc sums across an equality of boundary supports

The decorated torus support is propositionally identified with the Clifford torus.
These transports keep the actual Maslov map, evaluation point, finite witness and
relative class, and avoid relying on a non-exposed definition in a public signature.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Equality of supports identifies their actual relative homology classes. -/
@[expose] def transportDiscClass {S T : Set M} (h : S = T) : DiscClass T ≃ DiscClass S := by
  cases h
  exact Equiv.refl _

/-- Transport the fixed Maslov function along an equality of supports. -/
@[expose] def transportDiscMaslov {S T : Set M} (h : S = T) (μ : DiscClass T → ℤ) :
    DiscClass S → ℤ := μ ∘ (transportDiscClass h).symm

/-- Transport an actual boundary point along an equality of supports. -/
@[expose] def transportDiscPoint {S T : Set M} (h : S = T) (p : T) : S := by
  cases h
  exact p

/-- The actual finite evaluation fibre is unchanged by equality of supports. -/
theorem finite_maslovTwoEvaluationFiber_transport {S T : Set M} (h : S = T)
    (J : SmoothAlmostComplexStructure I M) (μ : DiscClass T → ℤ) (p : T)
    [Finite (MaslovTwoEvaluationFiber J μ p)] :
    Finite (MaslovTwoEvaluationFiber J (transportDiscMaslov h μ) (transportDiscPoint h p)) := by
  cases h
  exact inferInstanceAs (Finite (MaslovTwoEvaluationFiber J μ p))

/-- The decorated ring potential is the actual evaluation sum on the equal support,
with every relative class transported by the same equality. -/
theorem ringDiscPotential_eq_sum_transport {O R : Type} [CommRing R]
    (L : O → Set M) (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (o : O)
    {S : Set M} (h : L o = S) (J : SmoothAlmostComplexStructure I M)
    (μ : DiscClass S → ℤ) (p : S) [f : Finite (MaslovTwoEvaluationFiber J μ p)] :
    @V3.ringDiscPotential E H M O _ _ _ I _ _ _ L R _ w o J
      (transportDiscMaslov h μ) (transportDiscPoint h p)
      (finite_maslovTwoEvaluationFiber_transport h J μ p) =
      (letI := Fintype.ofFinite (MaslovTwoEvaluationFiber J μ p)
        ∑ u : MaslovTwoEvaluationFiber J μ p,
          (Additive.toMul (w ((PolygonClass.disc (X := TopCat.of M) L o).hom
            (transportDiscClass h u.1.val))) : Rˣ).val) := by
  cases h
  unfold V3.ringDiscPotential
  rfl

end JainFirst.Floer.V4
