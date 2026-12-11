module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalNeckReadback
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalFrozenClassReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientForestClassSewing
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionData
public import JainFirst.Floer.CompactControlledEmbeddedRetracts

/-!
# Exact fixed-pair class sewing for a completed compact forest state

The same original compact level packet and matched chain are retained.
Original all-root exterior probes restore the completed complement on
whole filled levels. Actual compact neck estimates and complete chord
identities then sew that complement. The coefficient node sum is the
literal original fixed-pair sum because the compact labels never change.

The completed state and the named original-root junction certificate are
explicit inputs until their actual finite construction is composed. No
whole-body convergence, neck estimate, retraction, or class identity is
assumed as a substitute for that construction.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.StripCompactness JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationChordMatching JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E]

local notation "Target" => (Dart E → UnitSphere)
local notation "Ambient" => (Dart E → Vec3)
local notation "I" => sphereProductModel (Dart E)
local notation "R2" => (ℝ × ℝ)

private theorem compact_fixed_pair_square_retracts
    {L₀ L₁ : Set Target}
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLo : L₀.Nonempty) (hHi : L₁.Nonempty) :
    IsClosed L₀ ∧ IsClosed L₁ ∧
      Nonempty (SquareNeighborhoodRetracts Target Ambient L₀ L₁) := by
  obtain ⟨Bl,hMl,hBl,hCl,hLagL,hrL⟩ := hL
  obtain ⟨Bu,hMu,hBu,hCu,hLagU,hrU⟩ := hU
  let _ := hMl
  let _ := hMu
  let _ := hBl
  let _ := hBu
  let _ := hCl
  let _ := hCu
  let j₀ : SmoothEmbedding Bl.model I ∞ Bl.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding Bl.embedding
      ⟨hLagL.isImmersion,hLagL.isEmbedding⟩
  let j₁ : SmoothEmbedding Bu.model I ∞ Bu.carrier Target :=
    SmoothEmbedding.ofIsSmoothEmbedding Bu.embedding
      ⟨hLagU.isImmersion,hLagU.isEmbedding⟩
  let e : SmoothEmbedding I 𝓘(ℝ,Ambient) ∞ Target Ambient :=
    SmoothEmbedding.ofIsSmoothEmbedding (sphereProductInclusion (Dart E))
      compact_bubble_native_embedding
  have hr₀ : range j₀ = L₀ := by
    simpa only [j₀, SmoothEmbedding.coe_ofIsSmoothEmbedding,
      BraneData.support] using hrL
  have hr₁ : range j₁ = L₁ := by
    simpa only [j₁, SmoothEmbedding.coe_ofIsSmoothEmbedding,
      BraneData.support] using hrU
  let : Nonempty Target := ⟨hLo.choose⟩
  let : Nonempty Bl.carrier := range_nonempty_iff_nonempty.mp (hr₀.symm ▸ hLo)
  let : Nonempty Bu.carrier := range_nonempty_iff_nonempty.mp (hr₁.symm ▸ hHi)
  have hClosedLo : IsClosed L₀ := by
    rw [← hrL]
    exact (isCompact_range hLagL.isImmersion.contMDiff.continuous).isClosed
  have hClosedHi : IsClosed L₁ := by
    rw [← hrU]
    exact (isCompact_range hLagU.isImmersion.contMDiff.continuous).isClosed
  refine ⟨hClosedLo,hClosedHi,?_⟩
  rw [← hr₀,← hr₁]
  exact nonempty_squareNeighborhoodRetracts_of_ambientEmbedding e j₀ j₁

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input : HamiltonianChord Pplus L₀ L₁} {output : HamiltonianChord Pminus L₀ L₁}
  {u : ℕ → ContinuationStrip (F.family.data b)
    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

/-- Exact compact class conservation from the explicit completed state.
Both whole filled-level convergence and original complete-chord neck
control are proved internally. The final bubble operand is the same
original forest's full fixed-pair integral class sum. -/
theorem compact_complete_state_fixed_pair_class_conservation
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hLLN : LimitLevelsComplete (ContinuationData.ofStripData Pminus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pminus Pminus L₀ L₁ L₀ L₁)
    (hLLP : LimitLevelsComplete (ContinuationData.ofStripData Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) Pplus Pplus L₀ L₁ L₀ L₁)
    (hFinN : Finite (HamiltonianChord Pminus L₀ L₁))
    (hFinP : Finite (HamiltonianChord Pplus L₀ L₁))
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
      u W.ordered δc δe B χ W.centralPunctures W.centralLimit)
    (hMatch : C.Matched)
    {σ : ℕ → ℕ} (hJunction : X.RootExteriorJunctions σ)
    (S : CoefficientForestCutState X.chosen.actual X.trees
      (fun _ _ hz ↦ hz) (fun _ _ hz ↦ hz)
      (fun n x ↦ (u n).atLower x) (fun n x ↦ (u n).atUpper x)
      Finset.univ σ) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧ ∀ᶠ n in atTop,
      (u (X.chosen.packing.subsequence (σ (τ n)))).polygonClass =
        (∑ j : Fin (W.length+1),
          if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
          else (C.level ⟨j,h⟩).strip.polygonClass) +
        X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  classical
  obtain ⟨hClosedLo,hClosedHi,⟨ret⟩⟩ :=
    compact_fixed_pair_square_retracts hL hU
      ⟨(u 0).map (0,0),(u 0).atLower 0⟩
      ⟨(u 0).map (0,1),(u 0).atUpper 0⟩
  obtain ⟨hOut,hIn,hvLo,hvHi,hvOut,hvIn⟩ :=
    W.matchedLevelSquare_full_chord_readback C hMatch
  have hMono : ∀ n,Monotone (fun j : Fin (W.length+1) ↦
      W.ordered.centre j (X.chosen.τ (X.chosen.retains.select (σ n)))) := by
    intro n
    have hStrict : StrictMono (fun j : Fin (W.length+1) ↦
        W.ordered.centre j (X.chosen.τ (X.chosen.retains.select (σ n)))) :=
      fun j k hjk ↦ W.ordered.increasing
        (X.chosen.τ (X.chosen.retains.select (σ n))) j k hjk
    exact hStrict.monotone
  have hBody : ∀ j : Fin (W.length+1),
      TendstoLocallyUniformlyOn
        (fun n (z : R2) ↦ stripMap (S.square n)
          (z.1+W.ordered.centre j
            (X.chosen.τ (X.chosen.retains.select (σ n))),z.2))
        (stripMap (W.matchedLevelSquare C j)) atTop Floer.closedStrip := by
    intro j
    have hWhole := X.complete_state_whole_filled_levels hJunction S j
    have h := hWhole.congr_right (W.filled_eq_matchedLevelSquare C j)
    have hRead :
        (fun n (z : R2) ↦ signedStripPhysicalMap (S.square n)
          (z+(W.ordered.centre j
            (X.chosen.τ (X.chosen.retains.select (σ n))),0))) =
        (fun n (z : R2) ↦ stripMap (S.square n)
          (z.1+W.ordered.centre j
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
      ret hClosedLo hClosedHi (W.matchedLevelChords C) hOut hIn
      (W.matchedLevelSquare C) hvLo hvHi hvOut hvIn hMono hBody
      (fun ε hε ↦ compact_packing_eventually_original_necks F b
        hL hU hLLN hLLP hFinN hFinP hB W X.chosen C hMatch σ S.clock_strict ε hε)
  have hLevels :
      (∑ j,signedSquareClass (stripLabels L₀ L₁) false true
        (W.matchedLevelSquare C j) (hvLo j) (hvHi j)) =
      ∑ j : Fin (W.length+1),
        if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
        else (C.level ⟨j,h⟩).strip.polygonClass :=
    Finset.sum_congr rfl (fun j _ ↦ W.matchedLevelSquare_polygon_class C j)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [hClass] with n hn
  rw [hLevels,X.coefficient_sum_eq_fixedPairBubbleClasses] at hn
  exact (continuation_polygonClass_eq_signedSquareClass
    (u (X.chosen.packing.subsequence (σ (τ n))))).trans hn

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.compact_complete_state_fixed_pair_class_conservation
