module

public import JainFirst.Unconditional.ContinuationJets.CompactApplication
public import JainFirst.Unconditional.ContinuationJets.PaperClosedLabels

/-!
# Physical jets for all nine original continuation problems

The action is relative to exactly its original four predecessors: coherent
correction states and their exponential estimate, smooth recovery with the
original traces and full chords, the physical equation, and finite energy.
The final theorem adds no geometric bootstrap, gradient, compact-confinement,
or physical-convergence assumption. Those inputs are proved from the original
paper geometry and the literal correction bound.

Every stored member, both breaking signs, both moving directions, every
supplied retained family, and every whole cofinal sequence are covered. No
datum, positive weight, frame family, correction state, neck threshold or
phase is selected again.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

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

/-- The complete physical-jet contract for the supplied original paper
families. The state-level definitions construct native recoveries from the
original predecessor conclusions on their literal maps. -/
def PaperPhysicalJets (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .compactPhysical _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .compactFinal _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ ∀ b, CompactPhysicalJets (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ ∀ c, MovingPhysicalJets (T c)

/-- All geometric upgrades are discharged for the original nine paper
classes. The whole sequence converges in every within-chart derivative,
including at both boundary lines. -/
theorem paperPhysicalJets_of_nonnegative (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hδ : 0 ≤ δ) (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperPhysicalJets hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (stageNondegenerateEnd G φ Pm s rfl)
        (isClosed_vertexConstraint G) (paper_stage_isClosed s) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactPhysical i Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | compactFinal i Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (finalNondegenerateEnd G φ hR edge (Physical i) i (paperEnd hQ i))
        (paper_final_lower_isClosed G (Physical i))
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToIncoming P s Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | incomingToOrdinary P s Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Physical (s, false)) (s, false)
          (paperEnd hQ (s, false)))
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedCompact pm pp i Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data pm i) i (hQ pm i).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge i) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | ordinaryToSelectedIncoming P s p Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedIncomingToOrdinary P s p Kf =>
      exact fun b ↦ compactPhysicalJets_of_nondegenerateEnd
        (cylNondegenerateEnd G φ hR edge (Q.data p (s, false)) (s, false)
          (hQ p (s, false)).2.2.2.2.2.1)
        (isClosed_vertexConstraint G)
        (paper_compact_upper_isClosed hR (Fact.out (p := R < 1 / 8)) edge (s, false)) (T b) hδ
        (negativeExactCollar_of_fixed (Kf.family.exact_negative b))
        (positiveExactCollar_of_fixed (Kf.family.exact_positive b))
  | selectedMoving s he p b forward Kf =>
      intro c
      apply movingPhysicalJets_of_upgrades (T c) hδ
      · intro input output u v hv hval
        exact selected_moving_jets_of_locallyUniformly G φ edge hRef Up hUp hR WB s a
          (retainedData hQ W p s b) forward Kf c u hv hval
      · intro input output u length hLength v hv hval
        exact selected_moving_negative_endpoint_jets G φ edge hRef Up hUp hR WB s a
          (retainedData hQ W p s b) forward Kf c u length hLength hv hval
      · intro input output u length hLength v hv hval
        exact selected_moving_positive_endpoint_jets G φ edge hRef Up hUp hR WB s a
          (retainedData hQ W p s b) forward Kf c u length hLength hv hval

/-- **Action `continuation-maps--breaking-physical-jets`.** The original
positive paper weight and original retained families prove the whole action,
relative to its four explicit original predecessor conclusions. -/
theorem paperPhysicalJets (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    PaperPhysicalJets hQ W ordinaryAxes F aL δ problem T :=
  paperPhysicalJets_of_nonnegative hQ W ordinaryAxes F aL hWeight.1.1.1.le problem T

/-- Specialization to the named original retained choice. The universal
theorem above also applies to a supplied coherent refinement of that choice. -/
theorem retainedPaperPhysicalJets (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperPhysicalJets hQ W ordinaryAxes F aL δ problem
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le problem) :=
  paperPhysicalJets hQ W ordinaryAxes F aL hWeight problem _

end JainFirst.Unconditional.ContinuationJets
