module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperArea
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperFrozenDegree
public import JainFirst.Pairwise.NativeCylindricalTraceCharacters

/-! # The complete upper physical area has the original graph degree -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open GraphCoefficients.NativeStageArea JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "L" => cobordismFixedBoundaryLower profile
  (compactSupport edge (chordFinalLower P G.vertexConstraint))
local notation "U" => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance upperDegreeTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance upperDegreeTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The upper physical area is `2π` times the sum of the already
registered original graph degrees**, including every sphere factor. -/
theorem pairDiscArea_upper_eq_two_pi_mul_originalDegree
    (B : DiscClass (M := Target) (stripLabels L U true)) :
    pairDiscArea RD (lowerEmbedding G φ edge P hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P hprofile) (upperEmbedding_range edge hR s)
      (lowerEmbedding_isLagrangian G φ edge P hprofile) (upperEmbedding_isLagrangian edge hR s)
      true B =
      (2 * Real.pi) * ((∑ e : E,
        movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
          (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile
          (PolygonClass.disc (X := TopCat.of Target) (stripLabels L U) true B) e : ℤ) : ℝ) := by
  have hdisc : movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile
      (PolygonClass.disc (X := TopCat.of Target) (stripLabels L U) true B) =
      actualUpperDegrees edge hR (Fact.out (p := R < 1 / 8)) s B :=
    movingEvaluation_upper_disc G φ edge (chordTimeOneHomeomorph P hω)
      (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile B
  rw [pairDiscArea_upper_eq_trace_add_originalStage edge G φ P hprofile hR s B,
    cylindricalTraceRelativeArea_eq_two_pi_mul_halfMaslov,
    nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees,
    hdisc, actualUpperDegrees_sum]
  push_cast
  ring

end JainFirst.Unconditional.ContinuationCollaredAreaDegree
