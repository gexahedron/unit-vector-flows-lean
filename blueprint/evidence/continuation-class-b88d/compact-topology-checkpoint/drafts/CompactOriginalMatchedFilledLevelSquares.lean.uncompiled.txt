module

public import JainFirst.Unconditional.ContinuationChordMatching.Chain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleForestLevels
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Floer.ContinuationEnergy
public import Mathlib.Topology.Separation.Hausdorff
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.StripDomain
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-!
# The same compact filled levels and matched squares

Every witness below belongs to one supplied CompactForestLevelReadback W.
The matched chain may record different exceptional sets, but its physical
levels are limits of the same original maps on W.ordered. Uniqueness off
the finite union and horizontal-line density identify the whole closed
strip, including both edges and every stored exceptional point.

The square maps and complete chord list are taken literally from the
supplied chain. Fixed compact labels already agree across every level;
no coefficient enlargement or replacement source map is required.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationEndWindowPassage ContinuationChordMatching

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "CI" => ChordInterval
local notation "R2" => (ℝ × ℝ)

private theorem closedStrip_eqOn_of_eqOn_off_finite
    {M : Type} [TopologicalSpace M] [T2Space M]
    (Z : Finset R2) {f g : R2 → M}
    (hf : ContinuousOn f Floer.closedStrip) (hg : ContinuousOn g Floer.closedStrip)
    (hEq : EqOn f g (Floer.closedStrip \ (Z : Set R2))) :
    EqOn f g Floer.closedStrip := by
  classical
  intro z hz
  let F : Finset ℝ := Z.image Prod.fst
  have hDense : Dense ((F : Set ℝ)ᶜ) := by
    rw [Set.compl_eq_univ_sdiff]
    exact (dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finset F
  have hLine : Continuous (fun x : ℝ ↦ (x,z.2)) :=
    continuous_id.prodMk continuous_const
  have hMem (x : ℝ) : (x,z.2) ∈ Floer.closedStrip := hz
  have hfLine : Continuous (fun x : ℝ ↦ f (x,z.2)) :=
    hf.comp_continuous hLine hMem
  have hgLine : Continuous (fun x : ℝ ↦ g (x,z.2)) :=
    hg.comp_continuous hLine hMem
  have hLineEq : (fun x : ℝ ↦ f (x,z.2)) = (fun x : ℝ ↦ g (x,z.2)) := by
    apply Continuous.ext_on hDense hfLine hgLine
    intro x hx
    apply hEq
    refine ⟨hMem x,?_⟩
    intro hZ
    exact hx (Finset.mem_image.2 ⟨(x,z.2),hZ,rfl⟩)
  exact congrFun hLineEq z.1


variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {δc δe B χ : ℝ}

namespace CompactForestLevelReadback

variable (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (C : MatchedLevelChain (compactForestSignedEnd Pminus Pplus)
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ)
    u W.ordered δc δe B χ W.centralPunctures W.centralLimit)

private theorem central_filled_eq_same_matched_strip :
    EqOn W.centralFilled (stripMap C.central.strip.map) Floer.closedStrip := by
  apply closedStrip_eqOn_of_eqOn_off_finite
    (physicalPunctures W.centralPunctures)
    W.centralRemoval.smooth.continuousOn C.central.strip.continuous_stripMap.continuousOn
  intro z hz
  exact (W.centralRemoval.eq_off hz).trans (C.central.agrees z hz).symm

private theorem escaping_filled_eq_same_matched_strip
    (j : {j : Fin (W.length+1) // j ≠ W.ordered.zeroIndex}) :
    EqOn (W.endFilled j) (stripMap (C.level j).strip.map) Floer.closedStrip := by
  have hContinuous : ContinuousOn (stripMap (C.level j).strip.map) Floer.closedStrip := by
    simpa only [Strip.toContinuation_map] using
      (C.level j).strip.toContinuation.continuous_stripMap.continuousOn
  apply closedStrip_eqOn_of_eqOn_off_finite (W.endPunctures j ∪ (C.level j).Z)
    (W.endPackets j).2.1.smooth.continuousOn hContinuous
  intro z hz
  have hzW : z ∈ Floer.closedStrip \ (W.endPunctures j : Set R2) :=
    ⟨hz.1,fun h ↦ hz.2 (Finset.mem_union.2 (Or.inl h))⟩
  have hzC : z ∈ Floer.closedStrip \ ((C.level j).Z : Set R2) :=
    ⟨hz.1,fun h ↦ hz.2 (Finset.mem_union.2 (Or.inr h))⟩
  have hW := (W.endPackets j).2.2.values_off.tendsto_at hzW
  obtain ⟨_hSmooth,hValues,_hJets⟩ := native_escaping_real_readout
    (fun n ↦ u (W.ordered.subsequence n)) (W.ordered.centre j) (C.level j).profile.limit
  have hC : Tendsto
      (fun n ↦ selectedBubbleWindowMap u W.ordered.subsequence (W.ordered.centre j) n z)
      atTop (𝓝 (realRead (C.level j).v z)) :=
    hValues.tendsto_at hzC
  have hUnique : realRead (W.endLimit j) z = realRead (C.level j).v z :=
    tendsto_nhds_unique hW hC
  exact ((W.endPackets j).2.1.eq_off hzW).trans
    (hUnique.trans ((C.level j).agrees z hzC).symm)

/-- The completed square at the same original ordered index. -/
def matchedLevelSquare (j : Fin (W.length+1)) : C(CI × CI, X) :=
  if h : j = W.ordered.zeroIndex then C.central.strip.map
  else (C.level ⟨j,h⟩).strip.map

/-- The original output followed by the full input paths of the supplied
matched chain, in its existing order. -/
def matchedLevelChords : Fin (W.length+2) → C(CI, X) :=
  Fin.cases output C.inPath

/-- Equality of the literal original filled levels on the whole closed
strip, without an empty-puncture hypothesis or another selector. -/
theorem filled_eq_matchedLevelSquare (j : Fin (W.length+1)) :
    EqOn (W.filled j) (stripMap (W.matchedLevelSquare C j)) Floer.closedStrip := by
  by_cases hj : j = W.ordered.zeroIndex
  · simpa only [filled,matchedLevelSquare,hj,dite_true] using
      W.central_filled_eq_same_matched_strip C
  · simpa only [filled,matchedLevelSquare,hj,dite_false] using
      W.escaping_filled_eq_same_matched_strip C ⟨j,hj⟩

/-- The two labels are the original fixed compact labels at every level. -/
theorem matchedLevelSquare_labels (j : Fin (W.length+1)) (x : CI) :
    W.matchedLevelSquare C j (x,0) ∈ L₀ ∧
      W.matchedLevelSquare C j (x,1) ∈ L₁ := by
  by_cases hj : j = W.ordered.zeroIndex
  · rw [matchedLevelSquare,dite_eq_left hj]
    exact ⟨C.central.strip.atLower x,C.central.strip.atUpper x⟩
  · rw [matchedLevelSquare,dite_eq_right hj]
    exact ⟨(C.level ⟨j,hj⟩).strip.atLower x,(C.level ⟨j,hj⟩).strip.atUpper x⟩

/-- Exact full chords and both fixed labels for continuous sewing of
the same original ordered levels. -/
theorem matchedLevelSquare_full_chord_readback (hMatch : C.Matched) :
    W.matchedLevelChords C 0 = output ∧
    W.matchedLevelChords C (Fin.last (W.length+1)) = input ∧
    (∀ j x,W.matchedLevelSquare C j (x,0) ∈ L₀) ∧
    (∀ j x,W.matchedLevelSquare C j (x,1) ∈ L₁) ∧
    (∀ j t,W.matchedLevelSquare C j (0,t) =
      W.matchedLevelChords C j.castSucc t) ∧
    (∀ j t,W.matchedLevelSquare C j (1,t) =
      W.matchedLevelChords C j.succ t) := by
  have hStart : chordStart = (0 : CI) := Subtype.ext rfl
  have hFinish : chordFinish = (1 : CI) := Subtype.ext rfl
  have hIn (j : Fin (W.length+1)) :
      W.matchedLevelChords C j.succ = C.inPath j := rfl
  have hOut (j : Fin (W.length+1)) :
      W.matchedLevelChords C j.castSucc = C.outPath j := by
    refine Fin.cases hMatch.1.symm (fun k ↦ ?_) j
    rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl,hIn]
    exact hMatch.2.2 k
  have hMapOut (j : Fin (W.length+1)) (t : CI) :
      W.matchedLevelSquare C j (0,t) = C.outPath j t := by
    by_cases hj : j = W.ordered.zeroIndex
    · simpa only [matchedLevelSquare,MatchedLevelChain.outPath,dite_eq_left hj,hStart]
        using C.central.strip.atOutput t
    · simpa only [matchedLevelSquare,MatchedLevelChain.outPath,dite_eq_right hj,hStart]
        using (C.level ⟨j,hj⟩).strip.atOutput t
  have hMapIn (j : Fin (W.length+1)) (t : CI) :
      W.matchedLevelSquare C j (1,t) = C.inPath j t := by
    by_cases hj : j = W.ordered.zeroIndex
    · simpa only [matchedLevelSquare,MatchedLevelChain.inPath,dite_eq_left hj,hFinish]
        using C.central.strip.atInput t
    · simpa only [matchedLevelSquare,MatchedLevelChain.inPath,dite_eq_right hj,hFinish]
        using (C.level ⟨j,hj⟩).strip.atInput t
  exact ⟨rfl,(hIn (Fin.last W.length)).trans hMatch.2.1,
    fun j x ↦ (W.matchedLevelSquare_labels C j x).1,
    fun j x ↦ (W.matchedLevelSquare_labels C j x).2,
    fun j t ↦ (hMapOut j t).trans (DFunLike.congr_fun (hOut j).symm t),
    fun j t ↦ (hMapIn j t).trans (DFunLike.congr_fun (hIn j).symm t)⟩

/-- The signed square is the actual polygon class of the same completed
central or autonomous strip, with both original fixed labels. -/
theorem matchedLevelSquare_polygon_class (j : Fin (W.length+1)) :
    signedSquareClass (stripLabels L₀ L₁) false true (W.matchedLevelSquare C j)
      (fun x ↦ (W.matchedLevelSquare_labels C j x).1)
      (fun x ↦ (W.matchedLevelSquare_labels C j x).2) =
      if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
      else (C.level ⟨j,h⟩).strip.polygonClass := by
  by_cases hj : j = W.ordered.zeroIndex
  · rw [dite_eq_left hj]
    simpa only [matchedLevelSquare,dite_eq_left hj] using
      (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass C.central.strip).symm
  · rw [dite_eq_right hj]
    simpa only [matchedLevelSquare,dite_eq_right hj,Strip.toContinuation_map,
      Strip.toContinuation_polygonClass] using
      (ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass
        (C.level ⟨j,hj⟩).strip.toContinuation).symm

end CompactForestLevelReadback
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.filled_eq_matchedLevelSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.filled_eq_matchedLevelSquare

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_labels

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_full_chord_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_full_chord_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_polygon_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelSquare_polygon_class
