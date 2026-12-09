module

public import JainFirst.Unconditional.ContinuationPhysicalEquation.Retained

/-!
# The original physical equation for all required continuation problems

Action `continuation-maps--breaking-physical-equation`.
The match below retains all nine original paper constructors and all members
of their stored parameter families. Each branch covers both signs, every
original neck, and every regional zero with its inherited physical smoothness.
It holds for EVERY supplied `RetainedPaperFrames`, so a later coherent
selection is consumed directly without a second selection or equality premise.

This implication does not construct corrections or prove smooth recovery.
The original action remains conditional on those two separate prerequisites.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalEquation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "Λ" => JainFirst.Analysis.HilbertParameters

-- the instances of the statement (ContinuationBreakingFrames/Interfaces.lean and Paper.lean), reused
-- so that the types agree syntactically
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- The physical-equation implication for every member of every required
problem, using exactly the supplied original retained frames. -/
def PaperPhysicalEquation (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Prop :=
  match problem, T with
  | .ordinary _ _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .compactPhysical _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .compactFinal _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .ordinaryToIncoming _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .incomingToOrdinary _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .selectedCompact _ _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .ordinaryToSelectedIncoming _ _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .selectedIncomingToOrdinary _ _ _ _, T => ∀ b, CompactPhysicalEquation (T b)
  | .selectedMoving _ _ _ _ _ _, T => ∀ c, MovingPhysicalEquation (T c)

/-- All nine paper constructors satisfy the physical-equation implication
at the same nonnegative weight and for every supplied original frame family. -/
theorem paperPhysicalEquation (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperPhysicalEquation hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | compactPhysical i Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | compactFinal i Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | incomingToOrdinary Pord s Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | selectedCompact pminus pplus i Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ compactPhysicalEquation hδ (T b)
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ movingPhysicalEquation hδ (T c)

/-- The original selected family has the same pointwise-equation implication.
Any already supplied coherent correction states are handled by the universal
regional-zero clause, without choosing replacements. -/
theorem retainedPaperFrames_physicalEquation (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperPhysicalEquation hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem) :=
  paperPhysicalEquation hQ W ordinaryAxes F aL hδ problem
    (retainedPaperFrames hQ W ordinaryAxes F aL hδ problem)

end Paper

end JainFirst.Unconditional.ContinuationPhysicalEquation
