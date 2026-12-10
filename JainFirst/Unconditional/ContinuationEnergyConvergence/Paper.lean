module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper

/-!
# Energy convergence on every original paper continuation family

For every one of the nine original paper continuation constructors, the
energies of the literal recoveries of the supplied coherent correction
states converge to the sum of the original component energies. Both signs
of breaking and both moving directions are included. The limit is on the
whole original real neck tail.

The original positive packet weight supplies the end rates. The original
chord-limit and exact-collar certificates supply the actual preglue L2
bounds and energy limits. The correction estimate supplies vanishing L2
velocity error. All uses retain the same frames, endpoints, phase, complete
coordinate region and states; no corrected strip or energy limit is chosen
as an additional witness.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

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

/-- The full original-family energy limit for every allowed breaking of
all nine stored paper problems and the exact supplied retained frames. -/
def PaperEnergyConvergence (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactEnergyConvergence (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingEnergyConvergence (T c)

/-- **Action `continuation-maps--breaking-energy-convergence`.** The
same original positive packet weight and supplied retained family imply
energy convergence of every original coherent state function. The three
physical recovery properties refer to its literal maps. The end-rate,
compact-carrier, longitudinal-norm and actual preglue energy estimates are
discharged internally, for all nine constructors. -/
theorem paperEnergyConvergence (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperEnergyConvergence hQ W ordinaryAxes F aL δ problem T := by
  have hδ : 0 < δ := hWeight.1.1.1
  have hRates := paperRateSuppliers hQ W ordinaryAxes F aL hWeight problem
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinary Pm Pp s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactPhysical i Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactPhysical i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactFinal i Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.compactFinal i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.ordinaryToIncoming P s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.incomingToOrdinary P s Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL (.selectedCompact pm pp i Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.ordinaryToSelectedIncoming P s p Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactEnergyConvergence (T b) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.selectedIncomingToOrdinary P s p Kf) b)
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ movingEnergyConvergence (T c) hδ hRates
        (paperLimitLevelsComplete hQ W ordinaryAxes F aL
          (.selectedMoving s he p b forward Kf) c)
        (movingNegativeExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_negative c)
          forward s Kf.lower_negative_collar)
        (movingPositiveExactCollar G φ edge hR hRef Up hUp WB a (Kf.family.exact_positive c)
          forward s Kf.lower_positive_collar)

/-- The energy-limit conclusion for the original named retained frame choice.
The stronger theorem above also applies to every admissible continuation-
continuous refinement without changing that supplied refinement. -/
theorem retainedPaperEnergyConvergence (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperEnergyConvergence hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperEnergyConvergence hQ W ordinaryAxes F aL hWeight problem _

end JainFirst.Unconditional.ContinuationEnergyConvergence
