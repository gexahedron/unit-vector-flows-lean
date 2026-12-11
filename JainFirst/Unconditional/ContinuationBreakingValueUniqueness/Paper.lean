module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes

/-!
# Value uniqueness for every original selected continuation problem

All nine constructors, both breaking signs and both moving directions use
exactly the supplied retained frames and corrections. The original positive
weight and full coordinate region stay fixed. Only the common tolerance and
neck threshold are selected. Existence of coherent corrections remains an
original prerequisite; this theorem proves the missing absorption deduction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingValueUniqueness

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker (OriginalPacketCylindricalWeight)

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
local notation "Physical" => originalHeightData hRef Up hUp a

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

local instance valueUniquenessPaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance valueUniquenessPaperTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The full value-uniqueness contract on arbitrary supplied original
frame families. Every stored member admits common constants on any finite
allowed breaking carrier, with its same supplied phases and corrections. -/
def PaperValueUniqueness (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactFiniteValueUniqueness (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingFiniteValueUniqueness (T c)

/-- The absorption deduction on all nine original constructors, at every
nonnegative original weight, without reselecting any retained data. -/
theorem paperValueUniqueness_of_nonnegative (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hδ : 0 ≤ δ) (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperValueUniqueness hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | compactPhysical i Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | compactFinal i Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | ordinaryToIncoming P s Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | incomingToOrdinary P s Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | selectedCompact pm pp i Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | ordinaryToSelectedIncoming P s p Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | selectedIncomingToOrdinary P s p Kf => exact fun b ↦ compactFiniteValueUniqueness (T b) hδ
  | selectedMoving s he p b forward Kf => exact fun c ↦ movingFiniteValueUniqueness (T c) hδ

/-- The requested action at the unchanged positive paper weight. This
consumes arbitrary supplied correction data from the original coherent
producer and preserves every one of its selected witnesses. -/
theorem paperValueUniqueness (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperValueUniqueness hQ W ordinaryAxes F aL δ problem T :=
  paperValueUniqueness_of_nonnegative hQ W ordinaryAxes F aL hWeight.1.1.1.le problem T

end JainFirst.Unconditional.ContinuationBreakingValueUniqueness
