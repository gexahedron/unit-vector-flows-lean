module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Families

/-!
# The original paper-family native continuity contract

This contract covers all nine stored continuation problems on the supplied
retained family, every original member and both breaking signs. Its states,
gauges, whole regional sources, complete chord paths, moving direction and
original threshold remain fixed. The concrete equation-continuity adapter
must prove the contract on that identical supplied family.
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

/-- The complete original native-continuity conclusion on the same supplied
retained family of every paper problem. The original coherent correction
producer supplies the regional states and source-continuity clause. -/
def PaperRecoveryContinuity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactRecoveryContinuity (T b) hδ
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingRecoveryContinuity (T c) hδ

end JainFirst.Unconditional.ContinuationNativeContinuity
