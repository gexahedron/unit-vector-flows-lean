module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevels
public import JainFirst.Unconditional.ContinuationChordMatching.Paper

/-!
# A matched chain for the same retained manuscript levels

The actual retained all-site level object already contains all completed
puncture-removal witnesses and their original energy budget. Repackage those
literal fields as the existing OrderedFilledPunctureLevels input, then apply
the published matched-chain theorem on A.ordered itself.

The central and autonomous chord-end theorems, finite end chords, original
escaping limits and exact collar rays are the existing manuscript producers.
The only extra inputs are the problem's edge condition and the original
sequence energy bound. No matchedness, removal, limit, or neck conclusion is
assumed, and no selection of ordered levels is repeated.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationEndWindowPassage ContinuationChordMatching

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

local notation "CI" => ChordInterval

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "upper" => manuscriptUpper hR edge
local notation "hUpper" => manuscriptUpper_compatible hR edge

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a Uref}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E)) (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}



namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}
  (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)

/-- The existing manuscript matching theorem applies to this same A,
including its literal ordered clock and central concentration witnesses. -/
theorem exists_same_original_matchedLevelChain
    (he : edge ∉ s) (hB : ∀ n,(u n).energy ≤ B) :
    ∃ C : MatchedLevelChain Ends SignedLower Upper Carrier u A.ordered
      δc δe B χ A.centralPunctures A.centralLimit, C.Matched := by
  have hFilled : OrderedFilledPunctureLevels Ends SignedLower Upper Carrier Bret
      u A.ordered δe B χ A.centralPunctures A.centralLimit :=
    ⟨A.centralFilled,A.centralRemoval,A.endSign,A.endPunctures,A.endLimit,
      A.endTest,A.endRadius,A.endFilled,
      fun j ↦ ⟨(A.endPackets j).1,(A.endPackets j).2.1⟩,A.originalBudget⟩
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod
      (sphereProductForm_isSymplectic RD)).isNondegenerate
  have hTrack :
      JainFirst.Unconditional.ContinuationData.movingLowerTrack
        G edge hRef upper hUpper WB a forward = Lret := rfl
  refine exists_matchedLevelChain hf Ends SignedLower Upper Carrier
    (ContinuationChordEnds.selectedMoving_levels hQ W s he p b forward K c)
    (selectedMoving_autonomous hQ W s he p b forward K)
    (fun _ ↦ NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion
      edge WB) (fun positive ↦ by
      obtain ⟨δ,hδ,h⟩ := retained_cylindrical_escaping_limits
        G φ edge hQ W s p b forward K c positive
      refine ⟨δ,hδ,?_⟩
      intro v centres hEscape _bound hBound
      obtain ⟨σ,Z,w,hσ,-,-,hConc,hLimit⟩ :=
        h hδ le_rfl v centres hEscape hBound
      exact ⟨σ,Z,w,hσ,hConc,hLimit⟩)
    (rN := 0) (rP := 1) ?_ ?_
    (fun positive ↦ retained_cylindrical_tail_finite_chords hQ W s p b K he positive)
    ⟨o,rfl⟩ ⟨i,rfl⟩ u hB A.ordered A.central A.residual hFilled
  · simpa [hTrack] using selected_cylindrical_exact_endpoint_ray
      G φ edge hRef upper hUpper hR WB s a Aret forward K c false
  · simpa [hTrack] using selected_cylindrical_exact_endpoint_ray
      G φ edge hRef upper hUpper hR WB s a Aret forward K c true

end CylindricalBubbleAllSiteLevelReadback
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.exists_same_original_matchedLevelChain
