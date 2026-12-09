module

public import JainFirst.Unconditional.ContinuationCoherentClass.Compact
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Actual compact branes discharge the class-comparison geometry

The original nondegenerate endpoint supplies the two smooth embedded
brane presentations. Their closed supports in the compact sphere product
make those same carriers compact, so the existing tubular-retraction
theorem applies to their exact ranges. No class-comparison hypothesis is
added to the paper problem.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Analysis
  ContinuationBreakingFrames ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] compactFramesJetProper

variable {E : Type} [Fintype E]

local notation "M" => Dart E → UnitSphere
local notation "I" => sphereProductModel (Dart E)
local notation "form" => sphereProductForm (Dart E)

/-- Retractions of the actual original compact labels are constructed
from their original embedded presentations and closed supports. -/
theorem exists_compact_label_retracts
    {P : StripData form} {L₀ L₁ : Set M}
    (frame : NondegenerateEnd P L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) :
    ∃ n : ℕ, Nonempty (SquareNeighborhoodRetracts M (EuclideanSpace ℝ (Fin n)) L₀ L₁) := by
  let _ : frame.low.model.Boundaryless := frame.low_boundaryless
  let _ : frame.high.model.Boundaryless := frame.high_boundaryless
  let _ : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  let _ : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  have hj₀ := frame.nondegenerate.1.isSmoothEmbedding
  have hj₁ := frame.nondegenerate.2.1.isSmoothEmbedding
  let _ : CompactSpace frame.low.carrier := ⟨hj₀.isEmbedding.isCompact_iff.mpr (by
    simpa only [Set.image_univ, ← BraneData.support, frame.low_support] using hc₀.isCompact)⟩
  let _ : CompactSpace frame.high.carrier := ⟨hj₁.isEmbedding.isCompact_iff.mpr (by
    simpa only [Set.image_univ, ← BraneData.support, frame.high_support] using hc₁.isCompact)⟩
  obtain ⟨n, ⟨ret⟩⟩ := exists_squareNeighborhoodRetracts_of_smoothEmbedding hj₀ hj₁
  refine ⟨n, ⟨?_⟩⟩
  simpa only [← BraneData.support, frame.low_support, frame.high_support] using ret

variable {K : ContinuationData form} {Pm Pp : StripData form}
  {L₀ L₁ : Set M} {δ : ℝ}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀ L₁, ChordFlowCoordinates Pm L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀ L₁, ChordFlowCoordinates Pp L₀ L₁ x.val Wp}

/-- Both signs of every original compact breaking, with its supplied
retained frames and all regional states, have the correct signed class. -/
def CompactClassAddition
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeClassAddition (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveClassAddition (T.positive output x y w u).toPositiveBreakingFrames)

/-- Construct the comparison geometry from the original brane pair and
apply it to the caller's exact retained compact frame families. -/
theorem compactClassAddition_of_nondegenerateEnd [ProperSpace Wm] [ProperSpace Wp]
    {P : StripData form} (frame : NondegenerateEnd P L₀ L₁)
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (T : RetainedCompactBreakingFrames K (fun _ ↦ L₀) (fun _ ↦ L₁)
      lowerBrane upperBrane δ Pm Pp L₀ L₁ L₀ L₁ Cm Cp) :
    CompactClassAddition T := by
  obtain ⟨n, ⟨ret⟩⟩ := exists_compact_label_retracts frame hc₀ hc₁
  exact ⟨fun input x y w u ↦ negativeClassAddition ret hc₀ hc₁
      (T.negative input x y w u).toNegativeBreakingFrames,
    fun output x y w u ↦ positiveClassAddition ret hc₀ hc₁
      (T.positive output x y w u).toPositiveBreakingFrames⟩

end JainFirst.Unconditional.ContinuationCoherentClass
