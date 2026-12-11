module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalNearestExtraction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientForestClassSewing
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingNeckReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMatchedFilledLevelSquares
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts

/-! Coefficient-class conservation for the actual original cylindrical
forest. Every cut and whole-level limit is constructed from the same
chosen maximum packing. The original matched necks and full chord
readbacks then sew the continuous complement. No nearest-parent,
whole-body, state-update, cut-map, or class-conservation premise is
left as an input. -/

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
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

set_option pp.rawOnError true in
/-- On one strict further selection of the given original maximum
packing, the original coefficient class equals the classes of the same
matched level maps plus the exact original frozen-node classes.

The extraction is constructed with its nearest rows and its complete
dependent payload identity retained. The full filled-level convergence,
finite forest excision, original neck control and level sewing are proved
internally; the supplied matched chain is used literally. -/
theorem selectedMoving_original_forest_coefficient_conservation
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
            (coefficientView (fun q ↦ selectedTrack_subset_movingCoefficientLower
              G edge hRef Up hUp a WB forward q)
              (u (X.chosen.packing.subsequence (σ n)))).polygonClass =
            ((∑ j : Fin (A.length+1),
              signedSquareClass (stripLabels Low Uret) false true
                (A.matchedLevelSquare C j)
                (fun x ↦ (A.matchedLevelSquare_labels C j x).1)
                (fun x ↦ (A.matchedLevelSquare_labels C j x).2)) :
              PolygonClass (TopCat.of Target) (stripLabels Low Uret)) +
            ∑ j,X.trees.coefficientNodeClass (high := Uret)
              (fun r ↦ selectedTrack_subset_movingCoefficientLower
                G edge hRef Up hUp a WB forward
                (cylindricalOrderedRootTime A.ordered.zeroIndex A.endSign r.1 r.2.val))
              (fun _ ↦ Subset.rfl) j := by
  classical
  obtain ⟨X,hChosen,hNearest,hPayload,hLo,hHi,hOriginalLo,hOriginalHi,
      σ,hσ,hOriginal,S,hWhole⟩ :=
    P.exists_actual_complete_state_with_whole_filled_levels hB
  obtain ⟨ret⟩ := nonempty_movingCoefficientSquareNeighborhoodRetracts
    G φ edge hRef Up hUp a hR s
    ⟨(u 0).map (0,0),hOriginalLo 0 0⟩
    ⟨(u 0).map (0,1),hOriginalHi 0 0⟩
  have hClosedLo : IsClosed Low :=
    isClosed_movingCoefficientLower G edge hRef Up hUp a
  have hHiRange : Uret = range (upperEmbedding edge hR s) := by
    rw [upperBrane_support]
    exact (upperEmbedding_range edge hR s).symm
  have hClosedHi : IsClosed Uret := by
    rw [hHiRange]
    exact (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  obtain ⟨hOut,hIn,hvLo,hvHi,hvOut,hvIn⟩ :=
    A.matchedLevelSquare_full_chord_readback C hMatch
  have hMono : ∀ n,Monotone (fun j : Fin (A.length+1) ↦
      A.ordered.centre j (X.chosen.τ (X.chosen.retains.select (σ n)))) := by
    intro n
    have hStrict : StrictMono (fun j : Fin (A.length+1) ↦
        A.ordered.centre j (X.chosen.τ (X.chosen.retains.select (σ n)))) :=
      fun j k hjk ↦ A.ordered.increasing
        (X.chosen.τ (X.chosen.retains.select (σ n))) j k hjk
    exact hStrict.monotone
  have hBody : ∀ j : Fin (A.length+1),
      TendstoLocallyUniformlyOn
        (fun n (z : R2) ↦ stripMap (S.square n)
          (z.1+A.ordered.centre j
            (X.chosen.τ (X.chosen.retains.select (σ n))),z.2))
        (stripMap (A.matchedLevelSquare C j)) atTop Floer.closedStrip := by
    intro j
    have h := (hWhole j).congr_right (A.filledLevel_eq_matchedLevelSquare C j)
    have hRead :
        (fun n (z : R2) ↦ signedStripPhysicalMap (S.square n)
          (z+(A.ordered.centre j
            (X.chosen.τ (X.chosen.retains.select (σ n))),0))) =
        (fun n (z : R2) ↦ stripMap (S.square n)
          (z.1+A.ordered.centre j
            (X.chosen.τ (X.chosen.retains.select (σ n))),z.2)) := by
      funext n z
      change stripMap (S.square n) _ = stripMap (S.square n) _
      apply congrArg (stripMap (S.square n))
      exact Prod.ext (Prod.fst_add _ _)
        ((Prod.snd_add _ _).trans (add_zero _))
    rw [hRead] at h
    exact h
  obtain ⟨τ,hτ,hClass⟩ :=
    S.original_class_eq_levels_add_nodes_on_strict_refinement
      ret hClosedLo hClosedHi (A.matchedLevelChords C) hOut hIn
      (A.matchedLevelSquare C) hvLo hvHi hvOut hvIn hMono hBody
      (fun ε hε ↦ selectedMoving_packing_eventually_original_necks
        hQ W s p b K c he u hB A X.chosen C hMatch σ hσ ε hε)
  refine ⟨X,hChosen,hNearest,hPayload,σ ∘ τ,hσ.comp hτ,hOriginal.comp hτ,?_⟩
  simpa only [Function.comp_apply,coefficientView_class_readback] using hClass

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_forest_coefficient_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.selectedMoving_original_forest_coefficient_conservation
