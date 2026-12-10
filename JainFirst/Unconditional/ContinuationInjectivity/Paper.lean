module

public import JainFirst.Unconditional.ContinuationInjectivity.RetainedFamilies

/-!
# Neck injectivity for all nine original continuation problems

For every supplied original retained frame family, every matched breaking
and both breaking signs, the same correction states in the same fixed
physical slice give injective literal physical maps on a later neck ray.
The original exponential correction bound and original normalized phase
are exposed as the exact fields consumed by the proof. No injectivity,
small-shift uniqueness or physical convergence premise is added.

All nine paper constructors are covered, including either moving
direction. Only the neck threshold is increased; all retained witnesses
and the full original endpoints remain unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue
  ContinuationData ContinuationWeight OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  CylindricalEndData CylindricalEndData.Boundary CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker (OriginalPacketCylindricalWeight)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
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

/-- The original neck-injectivity statement for every supplied original
paper frame family. Each branch quantifies the same supplied correction
and physical-phase data, both signs, and all matched full endpoints. -/
def PaperNeckInjectivity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactNeckInjectivity (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingNeckInjectivity (T c)

/-- The original correction estimate and fixed phase imply literal-map
injectivity for all nine paper cases. No native regularity, inverse or
convergence conclusion is assumed. -/
theorem paperNeckInjectivity_of_nonnegative (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hδ : 0 ≤ δ) (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperNeckInjectivity hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | compactPhysical i Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | compactFinal i Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | ordinaryToIncoming P s Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | incomingToOrdinary P s Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | selectedCompact pm pp i Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | ordinaryToSelectedIncoming P s p Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | selectedIncomingToOrdinary P s p Kf => exact fun b ↦ compactNeckInjectivity (T b) hδ
  | selectedMoving s he p b forward Kf => exact fun c ↦ movingNeckInjectivity (T c) hδ

/-- **Action `continuation-maps--breaking-injectivity`.** At the original
retained paper weight, every supplied original family has the stated
neck injectivity relative to its original correction and phase inputs. -/
theorem paperNeckInjectivity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperNeckInjectivity hQ W ordinaryAxes F aL δ problem T :=
  paperNeckInjectivity_of_nonnegative hQ W ordinaryAxes F aL hWeight.1.1.1.le problem T

/-- Specialization to the named original retained frame choice. The
universal theorem also applies to the supplied coherent refinement. -/
theorem retainedPaperNeckInjectivity (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperNeckInjectivity hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperNeckInjectivity hQ W ordinaryAxes F aL hWeight problem _

end JainFirst.Unconditional.ContinuationInjectivity
