module

public import JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy
public import JainFirst.Pairwise.MixedStageDiscClassDifference

/-!
# Relative indices of the actual retained proper-stage derivatives

For every ordinary-stage member, its retained weight and any two same-ended
actual strips, the derivatives at zero of the already retained section charts
have the native Maslov difference of the original signed class. Each derivative
is identified with that same section's retained linearization using its actual
`HasFDerivAt` witness. No other chart, operator or analysis weight is chosen.

A single decomposition of the original class difference supplies the lower
vertex disc and upper stage disc for both the class equality and its Maslov
evaluation. This is a relative-index statement, without an energy, regularity,
gluing, recovered-strip or absolute-reference-index premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Mₛ" => Dt → UnitSphere

local instance nativeSelectedStageRelativeIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- The actual full derivatives of the retained charts, on their unchanged
weight-δ domains, have index difference equal to the native Maslov evaluation
of the original signed class difference `u - v`. The reference strip is any
actual strip with exactly the same complete ordered chord ends. -/
theorem nativeSelectedStage_chart_index_sub_eq_maslov
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o) :
    (fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0).index -
        (fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0).index =
      mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
  have hDu : fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0 =
      (selectedSection G φ family hw hs u).linearization :=
    (selectedSection G φ family hw hs u).hasFDerivAt.fderiv
  have hDv : fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0 =
      (selectedSection G φ family hw hs v).linearization :=
    (selectedSection G φ family hw hs v).hasFDerivAt.fderiv
  rw [hDu, hDv]
  exact nativeSelectedStage_selectedSection_index_sub_eq_maslov G φ family hw hs u v

/-- One pair of ordinary disc classes reconstructs the literal original
class difference and computes the difference of the actual retained chart
derivative indices, with the original lower/upper labels and signs. -/
theorem nativeSelectedStage_chart_index_sub_eq_disc
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u v : Strip (family.data stage) i o) :
    ∃ (a : DiscClass (M := Mₛ) G.vertexConstraint)
      (b : DiscClass (M := Mₛ) (edgeStage stage)),
      u.polygonClass - v.polygonClass =
          PolygonClass.disc (X := TopCat.of Mₛ)
            (stripLabels G.vertexConstraint (edgeStage stage)) false a +
          PolygonClass.disc (X := TopCat.of Mₛ)
            (stripLabels G.vertexConstraint (edgeStage stage)) true b ∧
        (fderiv ℝ (selectedSection G φ family hw hs u).chart.sectionMap 0).index -
          (fderiv ℝ (selectedSection G φ family hw hs v).chart.sectionMap 0).index =
          mixedStageDiscMaslov G φ none a + mixedStageDiscMaslov G φ (some stage) b := by
  obtain ⟨a, b, hClass, hMaslov⟩ := exists_mixedStage_discClass_difference G φ u v
  exact ⟨a, b, hClass,
    (nativeSelectedStage_chart_index_sub_eq_maslov G φ family hw hs u v).trans hMaslov⟩

end JainFirst.Pairwise
