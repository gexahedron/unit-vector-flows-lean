module
public import JainFirst.Unconditional.ContinuationBreakingTraces.Paper

/-! Read the boundary traces on the very frames chosen for equation continuity. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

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
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "RD" => RemainingDart edge

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

def comparison_traces (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) :
    RetainedPaperBoundaryTraces hQ W ordinaryAxes F aL δ problem T := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end (stageNondegenerateEnd G φ Pm s rfl) (T b)
  | compactPhysical i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) (T b)
  | compactFinal i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (finalNondegenerateEnd G φ hR edge _ i (paperEnd hQ i)) (T b)
  | ordinaryToIncoming Pord s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) (T b)
  | incomingToOrdinary Pord s Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (paperEnd hQ (s, false))) (T b)
  | selectedCompact pminus pplus i Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ i (hQ pminus i).2.2.2.2.2.1) (T b)
  | ordinaryToSelectedIncoming Pord s p Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) (T b)
  | selectedIncomingToOrdinary Pord s p Kf =>
      exact fun b ↦ retainedCompactBoundaryTraces <| compactBoundaryTracesOf_of_end
        (cylNondegenerateEnd G φ hR edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1) (T b)
  | selectedMoving s he p bCyl forward Kf =>
      let P₀ := originalHeightData hRef Up hUp a (∅, false)
      let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
        contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
      have hclosed₀ : IsClosed (range (lowerEmbedding G φ edge P₀ σ₀)) := by
        have h := JainFirst.Unconditional.ContinuationChordEnds.cylindricalLowerBrane_support_isClosed
          G φ edge P₀ σ₀
        rwa [lowerBrane_support, ← lowerEmbedding_range] at h
      have hclosed₁ : IsClosed (range (upperEmbedding edge hR s)) :=
        JainFirst.Unconditional.ContinuationChordEnds.cylindricalUpperBrane_support_isClosed edge hR s
      exact fun c ↦ retainedMovingBoundaryTraces <| movingBoundaryTracesOf_of_embeddings (lowerEmbedding G φ edge P₀ σ₀)
        (upperEmbedding edge hR s) hclosed₀ hclosed₁ (T c)

end Paper

end JainFirst.Unconditional.MovingChainMaps
