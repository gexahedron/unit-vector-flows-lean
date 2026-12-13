module

public import JainFirst.Unconditional.FixedContinuationCoverage.Compact
public import JainFirst.Unconditional.FixedContinuationCoverage.Moving
public import JainFirst.Unconditional.FixedContinuationCoverage.Supplied
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper

/-! On every selected continuation problem take the original preglue, frames, phase
and correction. Convergence of the two maps and their total energy gives exact
membership in that correction curve past any prescribed bound. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPreglueCloseness

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingTraces
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

def PaperCoverage (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .compactPhysical _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .compactFinal _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .selectedCompact _ _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactCoverage (T b) hδ
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingCoverage (T c) hδ

theorem paper_coverage (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (B : RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem T) :
    PaperCoverage hQ W ordinaryAxes F aL δ
      (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le problem T := by
  have hn := paperNearbyCoordinates_of_retained hQ W ordinaryAxes F aL hWeight problem T B
  have hd := paperBreakingPreglueCloseness hQ W ordinaryAxes F aL problem
  cases problem <;> intro b
  all_goals first
    | exact compact_coverage (T b) _ (hn b) ⟨(hd b).1,(hd b).2⟩
    | exact moving_coverage (T b) _ (hn b) ⟨(hd b).1,(hd b).2⟩

end JainFirst.Unconditional.FixedContinuationCoverage
