module

public import JainFirst.Pairwise.GraphVertexRoundWeights
public import JainFirst.Floer.GraphVertexDiscEvaluation
public import JainFirst.Pairwise.GenericGraphCirculation

/-!
# The complete native graph-vertex round disc sum

The sum is over the original marked conformal evaluation fibre, with its
actual full integral classes and the original native stage monomial. The
class-preserving geometric parametrization computes this finite sum exactly.
It vanishes at every point and every ordinary stage for the same conserved
edge units, including the already selected generic circulation field.

The Maslov condition is the existing `vertexMaslov`. Its identification with
the native determinant Maslov, the selected ordinary family's actual boundary
structure, and completed native endpoint charts remain separate obligations.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {K : Type} [Field K]

/-- Sum the original stage coefficient over the entire actual round
vertex-brane Maslov-two evaluation fibre, without a finiteness premise. -/
def graphVertexRoundWeightedCount (s : Finset E) (f : E → Kˣ)
    (p : G.vertexConstraint) : K :=
  letI : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
    Finite.of_equiv (V × Fin 3) (graphVertexMaslovTwoFibreEquiv G φ p).symm
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (vertexMaslov G φ) p)
  ∑ u : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p, (stageVertexDiscUnitWeight G φ s f u.1.val : K)

/-- The complete original fibre is reindexed by the actual vertex and
diagonal class, using the full integral class readback. -/
theorem graphVertexRoundWeightedCount_eq_class_sum (s : Finset E) (f : E → Kˣ)
    (p : G.vertexConstraint) :
    graphVertexRoundWeightedCount G φ s f p =
      ∑ v, ∑ i : Fin 3,
        (stageVertexDiscUnitWeight G φ s f (graphVertexDiscClass G φ v i p) : K) := by
  classical
  let : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
    Finite.of_equiv (V × Fin 3) (graphVertexMaslovTwoFibreEquiv G φ p).symm
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (vertexMaslov G φ) p)
  unfold graphVertexRoundWeightedCount
  calc
    _ = ∑ a : V × Fin 3,
        (stageVertexDiscUnitWeight G φ s f (graphVertexDiscClass G φ a.1 a.2 p) : K) := by
      apply Fintype.sum_equiv (graphVertexMaslovTwoFibreEquiv G φ p)
      intro u
      rw [graphVertexMaslovTwoFibreEquiv_class G φ p u]
    _ = _ := Fintype.sum_prod_type _

/-- The exact count formula has the original edge variables and reciprocal
circulation convention at every stage and every boundary point. -/
theorem graphVertexRoundWeightedCount_eq_sum (s : Finset E) (f : E → Kˣ)
    (p : G.vertexConstraint) :
    graphVertexRoundWeightedCount G φ s f p =
      ∑ v, ∑ i : Fin 3,
        ((f (φ v i).val.1 : K) ^ 2 * ((∏ j : Fin 3, f (φ v j).val.1)⁻¹ : Kˣ)) := by
  rw [graphVertexRoundWeightedCount_eq_class_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  rw [stageVertexDiscUnitWeight_diagonal]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]

/-- The full fibre count is independent of the actual evaluation point and
the upper-stage label while keeping the same global edge units. -/
theorem graphVertexRoundWeightedCount_independent (s t : Finset E)
    (f : E → Kˣ) (p q : G.vertexConstraint) :
    graphVertexRoundWeightedCount G φ s f p = graphVertexRoundWeightedCount G φ t f q := by
  rw [graphVertexRoundWeightedCount_eq_sum, graphVertexRoundWeightedCount_eq_sum]

/-- Literal conservation of the same edge units cancels the entire actual
graph-vertex round disc sum over any characteristic-two coefficient field. -/
theorem graphVertexRoundWeightedCount_eq_zero [CharP K 2] (s : Finset E)
    (f : E → Kˣ) (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : G.vertexConstraint) : graphVertexRoundWeightedCount G φ s f p = 0 := by
  rw [graphVertexRoundWeightedCount_eq_sum]
  apply Finset.sum_eq_zero
  intro v _
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hs : ∑ i : Fin 3, (f (φ v i).val.1 : K) ^ 2 = 0 := by
    have h := congrArg (fun z : K ↦ z ^ 2) (hflow v)
    simpa [Fin.sum_univ_three, add_sq, htwo] using h
  rw [← Finset.sum_mul, hs, zero_mul]

/-- Use the very same generic circulation already fixed by the graph proof;
no specialization, extension field, or new choice of weights is introduced. -/
theorem graphVertexRoundWeightedCount_generic_eq_zero (hb : G.Bridgeless)
    (s : Finset E) (p : G.vertexConstraint) :
    graphVertexRoundWeightedCount G φ s (GenericCirculation.circulation G hb) p = 0 :=
  graphVertexRoundWeightedCount_eq_zero G φ s (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p

end JainFirst.Pairwise.GraphCoefficients
