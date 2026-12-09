module

public import JainFirst.Unconditional.ContinuationCoherentClass.CompactGeometry
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingApplication
public import JainFirst.Unconditional.ContinuationJets.PaperClosedLabels

/-!
# Labelled class addition for all nine original continuation problems

This dispatch retains the caller's exact frame families, original datum,
full endpoint paths, positive weight, moving tracks and correction states.
The theorem proves the stronger regional class identity; recovery adds the
native-strip reading without selecting a new map. Physical jet, inverse,
phase, or norm-decay hypotheses are unnecessary for this topological step.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationJets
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

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

def PaperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactClassAddition (T b)
  | .selectedMoving _ _ _ _ forward _ => fun T ↦ ∀ c,
      MovingClassAddition (T c)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward chordStart)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward chordFinish)
        (ContinuationMovingCoefficientLabels.selectedTrack_subset_movingCoefficientLower
          G edge hRef Up hUp a (NativeCylindricalAdmissible.bufferedWindow W) forward)

/-- All actual label geometry is discharged for the original nine paper
constructors and every stored member. The original supplied frames and
weight are unchanged, and the tails work for every regional state. -/
theorem paperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperClassAddition hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (stageNondegenerateEnd G φ Pm s rfl)
        (isClosed_vertexConstraint G) (paper_stage_isClosed s) (T b)
  | compactPhysical i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | compactFinal i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (finalNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (paper_final_lower_isClosed G (Physical i))
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data pm i) i (hQ pm i).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b)
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactClassAddition_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b)
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ selectedMovingClassAddition G φ edge hRef Up hUp hR WB a s forward Kf c (T c)

/-- The named original retained choice is a specialization. The principal
statement above also accepts the exact family refined by the coherent
correction producer and does not make a second frame selection. -/
theorem retainedPaperClassAddition (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperClassAddition hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperClassAddition hQ W ordinaryAxes F aL problem _

end JainFirst.Unconditional.ContinuationCoherentClass
