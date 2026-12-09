module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Classes

/-!
# Actual Newton constructions for all nine original paper problems

This application uses the original packet weight and every supplied retained
family, including the continuous family selected by the equation-continuity
predecessor. Every original member, both breaking signs, the empty stage,
and both moving directions are included. No residual or nonlinear estimate
is an extra input; both are discharged from the existing original theorems.
The preceding sliced-inverse action remains explicit.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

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

local instance newtonPaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance newtonPaperTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

def PaperNewtonConstruction (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactNewtonConstruction (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingNewtonConstruction (T c)

/-- Original supplied-family construction for all nine paper cases. The
constructed zero families use precisely the original completed equations
and the supplied original one-phase inverses. -/
theorem paperNewtonConstruction (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperNewtonConstruction hQ W ordinaryAxes F aL δ problem T := by
  have hδ : 0 ≤ δ := hWeight.1.1.1.le
  have hResidual := paperResidualBounds hQ W ordinaryAxes F aL hWeight problem T
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | compactPhysical i Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | compactFinal i Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | ordinaryToIncoming P s Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | incomingToOrdinary P s Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | selectedCompact pm pp i Kf => exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactNewtonConstruction (T b) hδ (hResidual b)
  | selectedMoving s he p b forward Kf => exact fun c ↦ movingNewtonConstruction (T c) hδ (hResidual c)

end Paper

end JainFirst.Unconditional.ContinuationCoherentCorrections
