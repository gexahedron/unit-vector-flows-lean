module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Moving
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper

/-!
# Finite energy on every original paper continuation family

The theorem quantifies over the supplied retained family, every original
member, both signs of breaking, every admitted neck and every state of the
original full coordinate region.  Smoothness and the physical equation of
the literal map imply integrability of its original continuation density.
Consequently it applies to the very same zeros selected by any coherent
correction family.  No correction, frame, weight, endpoint or radius is
selected again, and no energy or native-strip membership is an input.

The original correction existence, smooth recovery and physical-equation
actions remain the predecessors of the application to coherent zeros.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- Finite original continuation energy on the whole regional carrier of
the supplied retained frames, for all nine stored paper problems. -/
def PaperFiniteEnergy (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactFiniteEnergy (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingFiniteEnergy (T c)

/-- **Action `continuation-maps--breaking-finite-energy`.** At the
original positive packet weight, every same retained frame family has
finite-energy physical solutions throughout its full original coordinate
region.  The original endpoint-rate and centre-L² inputs are discharged
internally.  Smoothness and equation are the two preceding recovery
properties of the very same literal map, not replacement-family data. -/
theorem paperFiniteEnergy (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperFiniteEnergy hQ W ordinaryAxes F aL δ problem T := by
  have hδ : 0 < δ := hWeight.1.1.1
  have hRates := paperRateSuppliers hQ W ordinaryAxes F aL hWeight problem
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinary Pm Pp s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactPhysical i Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactPhysical i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactFinal i Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactFinal i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToIncoming P s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.incomingToOrdinary P s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedCompact pm pp i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.ordinaryToSelectedIncoming P s p Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactFiniteEnergy (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.selectedIncomingToOrdinary P s p Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingFiniteEnergy (T c) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.selectedMoving s he p b forward Kf) c)
        (movingNegativeExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_negative c)
          forward s Kf.lower_negative_collar)
        (movingPositiveExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_positive c)
          forward s Kf.lower_positive_collar)

/-- The energy conclusion for the original named retained frame choice.
The stronger theorem above also applies to every admissible continuation-
continuous refinement without changing that supplied refinement. -/
theorem retainedPaperFiniteEnergy (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperFiniteEnergy hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperFiniteEnergy hQ W ordinaryAxes F aL hWeight problem _

end JainFirst.Unconditional.ContinuationFiniteEnergy
