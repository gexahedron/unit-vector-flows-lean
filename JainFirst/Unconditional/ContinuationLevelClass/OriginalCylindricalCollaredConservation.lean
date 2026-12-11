module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalForestClassConservation
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMatchedLevelClocks
public import JainFirst.Unconditional.ContinuationLevelClass.ActualCollaredForestClassTransfer
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents

/-!
# Actual outgoing collared conservation for the same original extraction

The coefficient identity is constructed from the original maximum packing.
The supplied matched chain is retained with its complete paths, actual smooth
profile clocks and exact completed maps. The actual collar endpoint corrections
telescope, and the original frozen payloads supply their explicit outgoing-graph
representatives. No conservation, graph-profile or endpoint-clock premise is
added to the actual original data.
-/



@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationRemovable JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a Uref}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef Up hUp hR WB s a Aret forward


open ContinuationBubbles ContinuationMovingCoefficientLabels

local notation "Low" => movingCoefficientLower G edge hRef Up hUp a
local notation "Support" => compactSupport edge (originalMovedLower G hRef Up hUp a)

open Pairwise.NativeContinuationBoundaryCollar

/-- The actual original sequence, the same selected maximum packing,
the same matched level pieces and the exact same frozen node family obey
outgoing collared conservation on one strict further original clock.

All profile and endpoint identities are derived from their literal selected
definitions. The complete coefficient equality is constructed internally;
it is not an additional assumption. -/
theorem selectedMoving_original_forest_collared_conservation
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n,(u n).energy ≤ B)
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u A.ordered δc δe B χ
        A.centralPunctures A.centralLimit)
    (hMatch : C.Matched) :
    ∃ X : CylindricalBubbleAllSiteExtraction hQ W s p b A,
      X.chosen = P ∧ NativeForestNearestRows X.trees.forest ∧
        HEq X.trees.forest.bubble (fun k ↦ (P.payload.terminal k).payload) ∧
        ∃ σ : ℕ → ℕ,StrictMono σ ∧
          StrictMono (X.chosen.packing.subsequence ∘ σ) ∧
          ∀ᶠ n in atTop,
            actualCollaredClass WB (continuous_movingBoundaryClock forward)
              (u (X.chosen.packing.subsequence (σ n))) Support Uret
              (fun _ ↦ rfl) (fun _ ↦ rfl) =
            (∑ j : Fin (A.length+1),
              actualCollaredClass WB ((A.matchedLevelProfileClock_data C).1 j)
                (A.matchedLevelContinuationPiece C j).2.2 Support Uret
                (A.matchedLevelContinuationPiece_lower C j) (fun _ ↦ rfl)) +
            ∑ j,originalOutgoingGraphNodeClass G edge hRef Up hUp a hR s
              (WB).outgoingProfile
              (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)).continuous
              (fun r : A.Site ↦ A.siteDatum r.1) (fun r : A.Site ↦ r.2.val)
              (fun r : A.Site ↦ NativeCylindricalSelectedComparison.movingProfile
                WB forward (cylindricalOrderedRootTime
                  A.ordered.zeroIndex A.endSign r.1 r.2.val))
              (fun r : A.Site ↦ (contDiff_movingProfile_at_boundary WB forward
                (cylindricalOrderedRootTime
                  A.ordered.zeroIndex A.endSign r.1 r.2.val)).continuous)
              (fun r : A.Site ↦ A.filledLevel r.1 r.2.val) X.trees j := by
  classical
  obtain ⟨X,hChosen,hNearest,hPayload,σ,hσ,hOriginal,hCoefficient⟩ :=
    selectedMoving_original_forest_coefficient_conservation
      hQ W s p b K c he u hB A P C hMatch
  obtain ⟨hClocks,hClockMatch,hStart,hFinish⟩ :=
    A.matchedLevelProfileClock_data C
  refine ⟨X,hChosen,hNearest,hPayload,σ,hσ,hOriginal,?_⟩
  filter_upwards [hCoefficient] with n hn
  apply (actual_collared_forest_conservation_iff_coefficient
    G edge hRef Up hUp a WB s
    (NativeCylindricalSelectedComparison.movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
    (fun _ ↦ rfl) u
    (fun r : A.Site ↦ A.siteDatum r.1) (fun r : A.Site ↦ r.2.val)
    (fun r : A.Site ↦ NativeCylindricalSelectedComparison.movingProfile
      WB forward (cylindricalOrderedRootTime
        A.ordered.zeroIndex A.endSign r.1 r.2.val))
    (fun r : A.Site ↦ (contDiff_movingProfile_at_boundary WB forward
      (cylindricalOrderedRootTime
        A.ordered.zeroIndex A.endSign r.1 r.2.val)).continuous)
    (fun r : A.Site ↦ A.filledLevel r.1 r.2.val) X.trees
    A.length
    (fun j ↦ (A.matchedLevelContinuationPiece C j).1)
    (fun j ↦ (A.matchedLevelContinuationPiece C j).2.1)
    C.inPath C.outPath (A.matchedLevelProfileClock C) hClocks
    (fun j ↦ (A.matchedLevelContinuationPiece C j).2.2)
    (A.matchedLevelContinuationPiece_lower C)
    hMatch.2.2 hClockMatch hMatch.1.symm hMatch.2.1.symm hStart hFinish
    (X.chosen.packing.subsequence (σ n))).mp
  simpa only [coefficientView_class_readback,
    A.matchedLevelContinuationPiece_map C] using hn

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_forest_collared_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_forest_collared_conservation
