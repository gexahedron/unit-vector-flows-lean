module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCollaredConservation
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMatchedLevelExistence
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteSelectedPacket

/-!
# Conservation for the actual retained manuscript family

The prescribed-packing theorem constructs a matched chain for the same
ordered level packet. The family theorem first obtains that packet and
its actual maximum packing from the existing manuscript producer.
The same extraction, full frozen payload identity and strict original
clock are retained in the outgoing collared conservation conclusion.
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

/-- A prescribed original all-site maximum packing has a matched chain
on its same ordered levels and exact outgoing collared conservation.
The chain and matchedness are produced internally from those literal levels. -/
theorem selectedMoving_original_packing_collared_conservation
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {δc δe B χ : ℝ} (hB : ∀ n,(u n).energy ≤ B)
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (P : CylindricalBubbleAllSitePacking hQ W s p b A) :
    ∃ C : MatchedLevelChain (fun _ ↦ Aret)
      (fun positive ↦ Lret (if positive then chordFinish else chordStart))
      (fun _ ↦ Uret) (fun _ ↦ Bret) u A.ordered δc δe B χ
        A.centralPunctures A.centralLimit,
      C.Matched ∧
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
  obtain ⟨C,hMatch⟩ := A.exists_same_original_matchedLevelChain he hB
  exact ⟨C,hMatch,selectedMoving_original_forest_collared_conservation
    hQ W s p b K c he u hB A P C hMatch⟩

/-- The retained manuscript family supplies its actual original level
packet, maximum packing and matched chain before giving outgoing collared
conservation. No A, P, C, cut, or conservation hypothesis is supplied by the
caller. The positive thresholds are the existing maximum-packet thresholds. -/
theorem retained_cylindrical_original_collared_conservation
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s) :
    ∃ (δc δe χ : ℝ),0 < δc ∧ 0 < δe ∧ 0 < χ ∧
      ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
        {o : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
        {B : ℝ},(∀ n,(u n).energy ≤ B) →
        ∃ A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ,
          ∃ P : CylindricalBubbleAllSitePacking hQ W s p b A,
            ∃ C : MatchedLevelChain (fun _ ↦ Aret)
                (fun positive ↦ Lret (if positive then chordFinish else chordStart))
                (fun _ ↦ Uret) (fun _ ↦ Bret) u A.ordered δc δe B χ
                  A.centralPunctures A.centralLimit,
              C.Matched ∧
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
  obtain ⟨δc,δe,χ,hδc,hδe,hχ,hSeq⟩ :=
    retained_cylindrical_all_site_maximum_packet hQ W s p b K c he
  refine ⟨δc,δe,χ,hδc,hδe,hχ,?_⟩
  intro _ _ u B hB
  obtain ⟨A,⟨P⟩⟩ := hSeq u hB
  exact ⟨A,P,selectedMoving_original_packing_collared_conservation
    hQ W s p b K c he u hB A P⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_packing_collared_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_packing_collared_conservation

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.retained_cylindrical_original_collared_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.retained_cylindrical_original_collared_conservation
