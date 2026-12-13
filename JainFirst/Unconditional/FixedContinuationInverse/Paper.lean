module
public import JainFirst.Unconditional.FixedContinuationInverse.MovingEstimate
public import JainFirst.Unconditional.FixedContinuationInverse.Ready
public import JainFirst.Unconditional.FixedContinuationInverse.Phase
public import JainFirst.Unconditional.FixedContinuationInverse.Common
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.Paper

public import JainFirst.Unconditional.FixedContinuationInverse.Both
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexOrdinary
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexEnds
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexIncoming
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian

/-! The sliced derivative on the original phase for every retained comparison problem. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 170000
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
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationPhysicalPhase

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {δ : ℝ}


open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.ContinuationNearbyCoordinates

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

def PaperEstimate (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    ∀ T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem,
      PaperPhaseContract hQ W ordinaryAxes F aL δ hδ problem T → Prop :=
  match problem with
  | .ordinary _ _ s Kf => fun T O ↦ CompactFor B₀ (nativeStageBrane s) Kf T O
  | .compactPhysical i Kf => fun T O ↦ CompactFor B₀ (Y i) Kf T O
  | .compactFinal i Kf => fun T O ↦
      CompactFor (chordFinalLowerBrane (Physical i) B₀) (Y i) Kf T O
  | .ordinaryToIncoming _ s Kf => fun T O ↦ CompactFor B₀ (Y (s,false)) Kf T O
  | .incomingToOrdinary _ s Kf => fun T O ↦ CompactFor B₀ (Y (s,false)) Kf T O
  | .selectedCompact _ _ i Kf => fun T O ↦ CompactFor B₀ (Y i) Kf T O
  | .ordinaryToSelectedIncoming _ s _ Kf => fun T O ↦ CompactFor B₀ (Y (s,false)) Kf T O
  | .selectedIncomingToOrdinary _ s _ Kf => fun T O ↦ CompactFor B₀ (Y (s,false)) Kf T O
  | .selectedMoving s _ p b _ Kf => fun T O ↦
      ∀ c, MovingFor hQ W s p b Kf c δ (T c) (O c)

theorem retained_estimate (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (h : PaperPhasePredecessor hQ W ordinaryAxes F aL δ
      (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le problem T) :
    PaperEstimate hQ W ordinaryAxes F aL δ
      (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le problem T
      (paperPhaseContract hQ W ordinaryAxes F aL δ _ problem T h) := by
  let refs := paperPhysicalReferences hQ W ordinaryAxes F aL δ problem T
  have hδ := originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight
  have hCont := hWeight.2.2.2.2.2.2.2.2.2.2
  have hOrd := hCont.1.2.2.1
  have hCyl := hCont.1.2.2.2.1
  have hs := hWeight.2.2.2.1
  have hr := hWeight.2.2.2.2.1
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  cases problem with
  | ordinary Pm Pp s Kf =>
    exact compact_for B₀ (nativeStageBrane s) Kf (ready_stage Pp s (hOrd Pp))
      (ready_stage Pm s (hOrd Pm)) T hδ.le refs h
  | compactPhysical i Kf =>
    exact compact_for B₀ (Y i) Kf (ready_physical hQ i hCyl) (ready_physical hQ i hCyl)
      T hδ.le refs h
  | compactFinal i Kf =>
    exact compact_for (chordFinalLowerBrane (Physical i) B₀) (Y i) Kf
      (ready_final hQ i hCyl) (ready_final hQ i hCyl) T hδ.le refs h
  | ordinaryToIncoming P s Kf =>
    exact compact_for B₀ (Y (s,false)) Kf (ready_physical hQ (s,false) hCyl)
      (ready_incoming P s (hOrd P)) T hδ.le refs h
  | incomingToOrdinary P s Kf =>
    exact compact_for B₀ (Y (s,false)) Kf (ready_incoming P s (hOrd P))
      (ready_physical hQ (s,false) hCyl) T hδ.le refs h
  | selectedCompact pm pp i Kf =>
    exact compact_for B₀ (Y i) Kf (ready_selected hQ pp i hs hr)
      (ready_selected hQ pm i hs hr) T hδ.le refs h
  | ordinaryToSelectedIncoming P s p Kf =>
    exact compact_for B₀ (Y (s,false)) Kf (ready_selected hQ p (s,false) hs hr)
      (ready_incoming P s (hOrd P)) T hδ.le refs h
  | selectedIncomingToOrdinary P s p Kf =>
    exact compact_for B₀ (Y (s,false)) Kf (ready_incoming P s (hOrd P))
      (ready_selected hQ p (s,false) hs hr) T hδ.le refs h
  | selectedMoving s he p b forward Kf =>
    exact fun c ↦ moving_for hQ W s p b Kf c δ ordinaryAxes F aL hWeight he hδ
      (T c) (refs c) (h c)

theorem paper_fixed_inverse (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    let hδ := (originalPacketWeight_pos hQ W ordinaryAxes F aL hWeight).le
    PaperEstimate hQ W ordinaryAxes F aL δ hδ problem
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ problem)
      (fixed_phase hQ W ordinaryAxes F aL hδ problem) :=
  retained_estimate hQ W ordinaryAxes F aL hWeight problem _
    (phase_from_equation hQ W ordinaryAxes F aL _ problem _
      (continuousRetainedPaperFrames_continuous hQ W ordinaryAxes F aL _ problem))

end JainFirst.Unconditional.FixedContinuationInverse
