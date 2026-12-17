module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Moving

/-!
# Smooth recovery for all nine original continuation problems

The theorem applies to every supplied retained frame family, including the
family selected by the equation-continuity construction. It never replaces
that choice with an independently selected family. The original state,
section, weight, preglue, boundary tracks and complete endpoint paths remain
literal throughout the fixed and moving cases.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationSmoothRecovery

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

local instance recoveryPaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance recoveryPaperTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The complete smooth-recovery contract on the supplied original frame
families. Each branch quantifies every member of its stored continuation
family, both breaking signs, every matched pair, every retained neck and
every zero in the full original tube region. -/
def PaperSmoothRecovery (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactSmoothRecovery (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingSmoothRecovery (T c)

/-- The original compact and moving geometry proves smooth recovery at any
nonnegative weight. No smoothness, physical equation, energy, native-strip
membership, reduced region or replacement frame family is a premise. -/
theorem paperSmoothRecovery_of_nonnegative (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hδ : 0 ≤ δ) (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperSmoothRecovery hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (stageNondegenerateEnd G φ Pm s rfl) (T b) hδ
  | compactPhysical i Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i)) (T b) hδ
  | compactFinal i Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (finalNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i)) (T b) hδ
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false))) (T b) hδ
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false))) (T b) hδ
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data pm i) i (hQ pm i).2.2.2.2.2.1) (T b) hδ
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1) (T b) hδ
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactSmoothRecovery_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1) (T b) hδ
  | selectedMoving s he p b forward Kf =>
      exact fun c ↦ selectedMovingSmoothRecovery G φ edge (Physical (∅, false))
        WB forward s hδ (T c)

/-- **The smooth-recovery action at the unchanged original paper weight.**
This universal-zero statement applies in particular to the literal zeros
of any supplied coherent correction family. Their existence, inverse and
continuity remain the separate original producer obligation. -/
theorem paperSmoothRecovery (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperSmoothRecovery hQ W ordinaryAxes F aL δ problem T :=
  paperSmoothRecovery_of_nonnegative hQ W ordinaryAxes F aL hWeight.1.1.1.le problem T

/-- The same theorem also applies to the already published retained choice;
this specialization does not impose that choice on later coherent families. -/
theorem retainedPaperSmoothRecovery (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperSmoothRecovery hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperSmoothRecovery hQ W ordinaryAxes F aL hWeight problem _

end JainFirst.Unconditional.ContinuationSmoothRecovery
