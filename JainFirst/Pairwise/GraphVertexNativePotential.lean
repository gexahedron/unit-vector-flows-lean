module

public import JainFirst.Pairwise.GraphVertexNativeMaslov

/-!
# Complete graph vertex potentials for the actual native determinant

The original Floer potential is computed on its entire native Maslov-two
evaluation fibre. Finiteness is derived, every full relative class is retained,
and the background and brane are the existing literal coefficient images.
The same conserved graph units cancel the count over the original field.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {K : Type} [Field K]

/-- Compute the genuine native potential for any original background
brane, with the original full insertion classes and derived finiteness. -/
theorem graphVertexNative_discPotential_eq_class_sum
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of (Ambient E))}
    (β : BackgroundBrane (vertexPair G) (ModuleCat.of ℤ (Additive Kˣ)) χ)
    (p : G.vertexConstraint) :
    letI := graphVertexNativeMaslovTwoFibre_finite G φ p
    discPotential (potentialProductStructure (Dart E)) β (mixedStageDiscMaslov G φ none) p =
      ∑ v, ∑ i : Fin 3, (Additive.toMul (α := Kˣ) (β.evaluate (graphVertexDiscClass G φ v i p)) : Kˣ).val := by
  classical
  let := graphVertexNativeMaslovTwoFibre_finite G φ p
  let := Fintype.ofFinite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (mixedStageDiscMaslov G φ none) p)
  unfold discPotential
  calc
    _ = ∑ a : V × Fin 3,
        (Additive.toMul (α := Kˣ) (β.evaluate (graphVertexDiscClass G φ a.1 a.2 p)) : Kˣ).val := by
      apply Fintype.sum_equiv (graphVertexNativeMaslovTwoFibreEquiv G φ p)
      intro u
      rw [graphVertexNativeMaslovTwoFibreEquiv_class G φ p u]
    _ = _ := Fintype.sum_prod_type _

/-- The actual native-determinant potential of the coefficient image of
the already fixed graph vertex brane. No finite-fibre premise is supplied. -/
def graphVertexNativeRoundDiscPotential (f : E → Kˣ) (p : G.vertexConstraint) : K :=
  letI := graphVertexNativeMaslovTwoFibre_finite G φ p
  discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f none)
    (mixedStageDiscMaslov G φ none) p

/-- The native determinant potential is the complete original class sum
with the same stage coefficient, at every ordinary stage. -/
theorem graphVertexNativeRoundDiscPotential_eq_class_sum (s : Finset E)
    (f : E → Kˣ) (p : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ f p =
      ∑ v, ∑ i : Fin 3,
        (stageVertexDiscUnitWeight G φ s f (graphVertexDiscClass G φ v i p) : K) := by
  rw [graphVertexNativeRoundDiscPotential,
    graphVertexNative_discPotential_eq_class_sum G φ (unitBranes G φ f none)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : Kˣ ↦ (z : K))
    (unitBranes_vertex_weight G φ s f (graphVertexDiscClass G φ v i p))

/-- The genuine native determinant potential equals the complete
geometric sum previously established on the original marked quotient. -/
theorem graphVertexNativeRoundDiscPotential_eq_count (s : Finset E)
    (f : E → Kˣ) (p : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ f p = graphVertexRoundWeightedCount G φ s f p := by
  rw [graphVertexNativeRoundDiscPotential_eq_class_sum G φ s,
    graphVertexRoundWeightedCount_eq_class_sum]

/-- The new native attachment changes no previously calculated original
potential; it proves the missing determinant identification. -/
theorem graphVertexNativeRoundDiscPotential_eq_existing (f : E → Kˣ)
    (p : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ f p = graphVertexRoundDiscPotential G φ f p := by
  rw [graphVertexNativeRoundDiscPotential_eq_count G φ ∅,
    graphVertexRoundDiscPotential_eq_count G φ ∅]

/-- The exact paper monomial formula holds for the entire actual native
Maslov-two fibre, with all original graph edge variables. -/
theorem graphVertexNativeRoundDiscPotential_eq_sum (f : E → Kˣ)
    (p : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ f p =
      ∑ v, ∑ i : Fin 3,
        ((f (φ v i).val.1 : K) ^ 2 * ((∏ j : Fin 3, f (φ v j).val.1)⁻¹ : Kˣ)) := by
  rw [graphVertexNativeRoundDiscPotential_eq_count G φ ∅,
    graphVertexRoundWeightedCount_eq_sum]

/-- The native determinant potential has the same value at all actual
points of the original graph vertex support. -/
theorem graphVertexNativeRoundDiscPotential_independent (f : E → Kˣ)
    (p q : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ f p = graphVertexNativeRoundDiscPotential G φ f q := by
  rw [graphVertexNativeRoundDiscPotential_eq_sum, graphVertexNativeRoundDiscPotential_eq_sum]

/-- Literal conservation of the same units cancels the entire native
determinant potential in the original characteristic-two field. -/
theorem graphVertexNativeRoundDiscPotential_eq_zero [CharP K 2] (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : G.vertexConstraint) : graphVertexNativeRoundDiscPotential G φ f p = 0 := by
  rw [graphVertexNativeRoundDiscPotential_eq_count G φ ∅]
  exact graphVertexRoundWeightedCount_eq_zero G φ ∅ f hflow p

/-- The generic circulation already fixed by the graph proof gives zero
native determinant potential, without a new field or coefficient choice. -/
theorem graphVertexNativeRoundDiscPotential_generic_eq_zero (hb : G.Bridgeless)
    (p : G.vertexConstraint) :
    graphVertexNativeRoundDiscPotential G φ (GenericCirculation.circulation G hb) p = 0 :=
  graphVertexNativeRoundDiscPotential_eq_zero G φ (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v)) p

/-- Directly apply the cancellation to the existing original Floer
potential, using the derived original native-fibre finiteness instance. -/
theorem graphVertexNative_discPotential_eq_zero [CharP K 2] (f : E → Kˣ)
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (p : G.vertexConstraint) :
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f none)
      (mixedStageDiscMaslov G φ none) p = 0 :=
  graphVertexNativeRoundDiscPotential_eq_zero G φ f hflow p

/-- The existing native Floer potential vanishes for the same generic
circulation already chosen in the graph theorem. -/
theorem graphVertexNative_discPotential_generic_eq_zero (hb : G.Bridgeless)
    (p : G.vertexConstraint) :
    discPotential (potentialProductStructure (Dart E))
      (unitBranes G φ (GenericCirculation.circulation G hb) none)
      (mixedStageDiscMaslov G φ none) p = 0 :=
  graphVertexNativeRoundDiscPotential_generic_eq_zero G φ hb p

end JainFirst.Pairwise.GraphCoefficients
