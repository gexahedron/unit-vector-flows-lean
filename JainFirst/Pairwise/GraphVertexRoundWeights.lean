module

public import JainFirst.Pairwise.GraphBaseCoefficientProduct
public import JainFirst.Pairwise.TrineRoundPotential
public import JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Pairwise.NativeCoefficientAssembly

/-!
# Actual graph-vertex disc weights at every ordinary stage

The coefficient is the original stage exponent evaluated on the literal
lower-boundary disc insertion. Its restriction is independent of the upper
stage. Inserting a trine class at one actual vertex gives exactly the local
inverse-circulation weight, with no endpoint gauge or new coefficient system.

These are full integral-class identities. No identification of the existing
`vertexMaslov` with the native determinant Maslov is asserted here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeTrineWeights NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- At every literal stage, the original lower-disc insertion reads exactly
the negative native vertex degree vector. -/
theorem stageExponent_vertexDisc (s : Finset E) (B : DiscClass G.vertexConstraint) :
    stageExponent G φ s
      (PolygonClass.disc (X := TopCat.of (Ambient E))
        (stripLabels G.vertexConstraint (edgeStage s)) false B) =
      -vertexDegrees G φ B := by
  change polygonExponent G φ (stageClassMap G s _) = _
  rw [stageClassMap_disc_vertex, polygonExponent_disc]
  rfl

variable {K : Type} [Field K]

/-- The literal native stage coefficient of a lower-boundary graph disc. -/
def stageVertexDiscUnitWeight (s : Finset E) (f : E → Kˣ)
    (B : DiscClass G.vertexConstraint) : Kˣ :=
  ∏ e, f e ^ stageExponent G φ s
    (PolygonClass.disc (X := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) false B) e

theorem stageVertexDiscUnitWeight_eq_vertexDegrees (s : Finset E) (f : E → Kˣ)
    (B : DiscClass G.vertexConstraint) :
    stageVertexDiscUnitWeight G φ s f B = ∏ e, f e ^ (-vertexDegrees G φ B e) := by
  exact congrArg (fun a : E → ℤ ↦ ∏ e, f e ^ a e)
    (stageExponent_vertexDisc G φ s B)

/-- The same vertex disc keeps its actual coefficient at all intermediate
stages, before imposing any circulation equation. -/
theorem stageVertexDiscUnitWeight_stage_independent (s t : Finset E)
    (f : E → Kˣ) (B : DiscClass G.vertexConstraint) :
    stageVertexDiscUnitWeight G φ s f B = stageVertexDiscUnitWeight G φ t f B := by
  rw [stageVertexDiscUnitWeight_eq_vertexDegrees, stageVertexDiscUnitWeight_eq_vertexDegrees]

/-- The full native graph coefficient factors through the actual vertex
projections, on every integral relative class. -/
theorem stageVertexDiscUnitWeight_eq_product (s : Finset E) (f : E → Kˣ)
    (B : DiscClass G.vertexConstraint) :
    stageVertexDiscUnitWeight G φ s f B =
      ∏ v, doubledTrineUnitWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
        (TopPair.singularHomologyMap (Floer.V4.vertexProjection G φ v) Zₘ 2 B) := by
  rw [stageVertexDiscUnitWeight_eq_vertexDegrees]
  calc
    _ = (baseEvaluation G φ f
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) false B)).toMul :=
      (baseEvaluation_disc_vertex G φ f B).symm
    _ = (vertexProductEvaluation G φ f
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (baseLabels G) false B)).toMul :=
      congrArg Additive.toMul (baseEvaluation_vertexProduct_disc_vertex G φ f B)
    _ = _ := by
      rw [vertexProductEvaluation_apply]
      apply Finset.prod_congr rfl
      intro v _
      erw [baseClassProjection_disc, nativePolygonWeight, nativePolygonEvaluation_disc]
      rfl

/-- Inserting one actual trine class yields precisely its local coefficient;
every constant complementary factor contributes one. -/
theorem stageVertexDiscUnitWeight_inserted (s : Finset E) (f : E → Kˣ)
    (v : V) (p : G.vertexConstraint) (B : DiscClass triangle) :
    stageVertexDiscUnitWeight G φ s f
      (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) =
      doubledTrineUnitWeight (fun i ↦ (f (φ v i).val.1)⁻¹) B := by
  classical
  rw [stageVertexDiscUnitWeight_eq_product, Finset.prod_eq_single v]
  · rw [vertexProjection_insertedClass]
  · intro w _ hw
    rw [vertexProjection_insertedClass_other G φ v w hw p B]
    simp [doubledTrineUnitWeight]
  · simp

/-- The full graph insertion class has the exact reciprocal-circulation
weight from the paper, without dropping its integral class. -/
theorem stageVertexDiscUnitWeight_diagonal (s : Finset E) (f : E → Kˣ)
    (v : V) (i : Fin 3) (p : G.vertexConstraint) :
    stageVertexDiscUnitWeight G φ s f (graphVertexDiscClass G φ v i p) =
      (f (φ v i).val.1) ^ 2 * (∏ j : Fin 3, f (φ v j).val.1)⁻¹ := by
  change stageVertexDiscUnitWeight G φ s f
    (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2
      (trineDiagonalBasis i)) = _
  rw [stageVertexDiscUnitWeight_inserted, doubledTrineUnitWeight_inverse_diagonalBasis]

end JainFirst.Pairwise.GraphCoefficients
