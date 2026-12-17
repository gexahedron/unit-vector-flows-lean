module

public import JainFirst.Pairwise.MixedStageVertexMaslovDegree
public import JainFirst.Pairwise.MixedStageStageMaslovDegree
public import JainFirst.Pairwise.NativeGraphBackground

/-!
# Actual closed Maslov integer and the original graph degrees

Two strips with the same original ordered end chords determine a signed
closed class. Its genuine determinant-square Maslov integer is twice the
sum of the original graph degrees of that same class. The relative-class
decomposition retains the literal lower vertex and upper stage supports.
No Fredholm-index witness or numerical calibration is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "σ" => sphereProductForm (Dart E)

/-- The actual closed determinant Maslov integer of two same-ended original
strips is twice their original graph-degree sum, with the order `u - v` on
both sides and no real-number cast or inverse-character sign change. -/
theorem nativeSelectedStage_closedMaslov_eq_two_sum_graphDegree
    {A : StripData σ} {stage : Finset E} {input output : mixedStageChord G A stage}
    (u v : Strip A input output) :
    mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) =
      2 * ∑ e : E, polygonDegrees G φ
        (mixedStagePairClassMap G stage (u.polygonClass - v.polygonClass)) e := by
  obtain ⟨a, b, hClass, hMaslov⟩ := exists_mixedStage_discClass_difference G φ u v
  have hvec : polygonDegrees G φ
      (mixedStagePairClassMap G stage (u.polygonClass - v.polygonClass)) =
        vertexDegrees G φ a + stageDegrees stage b := by
    rw [hClass, map_add, mixedStagePairClassMap_disc_lower, mixedStagePairClassMap_disc_upper,
      map_add]
    change polygonDegrees G φ
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) none a) +
      polygonDegrees G φ
        (PolygonClass.disc (X := TopCat.of (Ambient E)) (labels G) (some stage) b) =
      vertexDegrees G φ a + stageDegrees stage b
    rw [polygonDegrees_disc G φ none a, polygonDegrees_disc G φ (some stage) b]
    rfl
  have hsum : (∑ e : E, polygonDegrees G φ
      (mixedStagePairClassMap G stage (u.polygonClass - v.polygonClass)) e) =
        (∑ e : E, vertexDegrees G φ a e) + ∑ e : E, stageDegrees stage b e := by
    simp only [hvec, Pi.add_apply, Finset.sum_add_distrib]
  rw [hMaslov, mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees,
    mixedStageDiscMaslov_some_eq_two_sum_stageDegrees, hsum]
  ring

end JainFirst.Pairwise
