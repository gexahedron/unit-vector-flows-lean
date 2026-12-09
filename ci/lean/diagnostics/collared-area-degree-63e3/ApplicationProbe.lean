module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection

/-! Scratch diagnostic only; stricter heartbeat cutoff, no proof acceptance claim. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree.DiagnosticProbe

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open NativeCylindricalSelectedComparison
open JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "LowerFibre" => compactSupport edge (chordFinalLower P G.vertexConstraint)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) Upper
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hW" => contDiff_cylindricalTestProfile W.H (W.C + 1)
local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
  (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s W.outgoingProfile :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))

local instance actualClassesTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance actualClassesTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (pairArea RD
  (lowerEmbedding G φ edge P (profile := W.outgoingProfile) hW) (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) (L₁ := Upper)
  (lowerEmbedding_range G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_range edge hR s)
  (lowerEmbedding_isLagrangian G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ)


/- Stage 1: expose the unchanged original maps as ordinary typed functions. -/
private def probePhysicalArea (A : PolygonClass (TopCat.of Target) Labels) : ℝ :=
  area A

private def probeOriginalEvaluation (A : PolygonClass (TopCat.of Target) Labels) : E → ℤ :=
  ev A

private def probeAbstractArea (A : PolygonClass (TopCat.of Target) Labels) : ℝ :=
  probePhysicalArea G φ edge P hR s W A

private def probeAbstractEvaluation (A : PolygonClass (TopCat.of Target) Labels) : E → ℤ :=
  probeOriginalEvaluation G φ edge P hR s W A

run_cmd Lean.logInfo "PROBE_STAGE_1_END: typed original functions and abstract canonical classes"

/- Stage 2: fix the original class's own implicit ambient/form/data before application. -/

variable {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
  {lower upper lower' upper' : ChordInterval → Set Target}
  {input output : C(ChordInterval, Target)}
  {clock clock' : ChordInterval → ℝ}
  (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : ContinuationStrip K lower upper input output)
  (v : ContinuationStrip K' lower' upper' input output)
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) LowerFibre)
  (hUpper : ∀ c, upper c = Upper)
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) LowerFibre)
  (hUpper' : ∀ c, upper' c = Upper)


private def probeExplicitOriginalClass : PolygonClass (TopCat.of Target) Labels :=
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
    W hclock u LowerFibre Upper hLower hUpper

private def probeExplicitOriginalDifference : PolygonClass (TopCat.of Target) Labels :=
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
    W hclock u LowerFibre Upper hLower hUpper -
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
    W hclock' v LowerFibre Upper hLower' hUpper'

run_cmd Lean.logInfo "PROBE_STAGE_2_END: explicit original class and literal difference"

/- Stage 3: ordinary typed function applications to the exact original difference. -/
private def probeExplicitAliasArea : ℝ :=
  probePhysicalArea G φ edge P hR s W
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

private def probeExplicitAliasEvaluation : E → ℤ :=
  probeOriginalEvaluation G φ edge P hR s W
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

run_cmd Lean.logInfo "PROBE_STAGE_3_END: typed original function applications to literal difference"

/- Stage 4: determine whether explicit original-class parameters alone suffice. -/
private def probeExplicitDirectArea : ℝ :=
  area
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

run_cmd Lean.logInfo "PROBE_STAGE_4_END: direct original LinearMap application with explicit class parameters"

end JainFirst.Unconditional.ContinuationCollaredAreaDegree.DiagnosticProbe
