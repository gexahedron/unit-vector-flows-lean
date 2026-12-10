module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Paper
public import JainFirst.Unconditional.ContinuationNativeContinuity.RetainedAdapter

/-!
# Continuity of the exact retained paper recovery maps

The equation-continuity certificate is consumed on the very same supplied
retained family. Every original constructor and stored member is included.
The named-family corollary reads the already selected certified value; it
makes no second choice of a frame, correction, phase, weight or endpoint.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Unconditional.ContinuationEquationContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- **Action `continuation-maps--breaking-native-continuity`.** The
same certified original frames turn the supplied coherent source states
into a continuous family of literal compactified native maps, for all nine
paper constructors. All original thresholds and source gauges are retained. -/
theorem paperRecoveryContinuity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (hContinuous : PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem T) :
    PaperRecoveryContinuity hQ W ordinaryAxes F aL hδ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | compactPhysical i Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | compactFinal i Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactRecoveryContinuity (T b) hδ (hContinuous b)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingRecoveryContinuity (T c) hδ (hContinuous c)

/-- The conclusion for the exact certified original family selected by the
producer. This is a readback of its same value, not another frame selection. -/
theorem continuousRetainedPaperRecoveryContinuity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperRecoveryContinuity hQ W ordinaryAxes F aL hδ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  paperRecoveryContinuity hQ W ordinaryAxes F aL hδ problem
    (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem)
    (continuousRetainedPaperFrames_continuous hQ W ordinaryAxes F aL hδ problem)

end JainFirst.Unconditional.ContinuationNativeContinuity
