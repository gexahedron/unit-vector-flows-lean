module

public import JainFirst.Unconditional.ContinuationChordMatching.Chain
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevels
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Floer.ContinuationEnergy
public import Mathlib.Topology.Separation.Hausdorff
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.StripDomain
import all JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroLimit

/-!
# The same original filled levels and the same matched chain

The matched chain may record different exceptional sets and escaping limit
witnesses. Both witnesses are limits of the same original maps on the same
ordered clock. Uniqueness off their finite union, followed by continuity
along horizontal lines, identifies the complete physical levels including
both boundary edges and every recorded exceptional point.

The coefficient squares below are the literal maps of the supplied chain.
Their complete chord list is the original output followed by its input
paths; no completed level, original source, or clock is replaced.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationEndWindowPassage ContinuationChordMatching
  ContinuationMovingCoefficientLabels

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

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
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

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}


namespace CylindricalBubbleAllSiteLevelReadback

variable {hQ W s p b}
  (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
  (C : MatchedLevelChain
    (fun _ : Bool ↦ retainedData hQ W p s b)
    (fun plus : Bool ↦ NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward
      (if plus then chordFinish else chordStart))
    (fun _ : Bool ↦ NativeInterface.V2.BraneData.support (upperBrane edge hR s))
    (fun _ : Bool ↦ NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion
      edge (NativeCylindricalAdmissible.bufferedWindow W))
    u A.ordered δc δe B χ A.centralPunctures A.centralLimit)

local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a

private theorem central_filled_eq_same_matched_strip :
    EqOn A.centralFilled (stripMap C.central.strip.map) Floer.closedStrip := by
  apply closedStrip_eqOn_of_eqOn_off_finite
    (physicalPunctures A.centralPunctures)
    A.centralRemoval.smooth.continuousOn C.central.strip.continuous_stripMap.continuousOn
  intro z hz
  exact (A.centralRemoval.eq_off hz).trans (C.central.agrees z hz).symm

private theorem escaping_filled_eq_same_matched_strip
    (j : {j : Fin (A.length+1) // j ≠ A.ordered.zeroIndex}) :
    EqOn (A.endFilled j) (stripMap (C.level j).strip.map) Floer.closedStrip := by
  have hContinuous : ContinuousOn (stripMap (C.level j).strip.map) Floer.closedStrip := by
    simpa only [Strip.toContinuation_map] using
      (C.level j).strip.toContinuation.continuous_stripMap.continuousOn
  apply closedStrip_eqOn_of_eqOn_off_finite (A.endPunctures j ∪ (C.level j).Z)
    (A.endPackets j).2.1.smooth.continuousOn hContinuous
  intro z hz
  have hzA : z ∈ Floer.closedStrip \ (A.endPunctures j : Set R2) :=
    ⟨hz.1,fun h ↦ hz.2 (Finset.mem_union.2 (Or.inl h))⟩
  have hzC : z ∈ Floer.closedStrip \ ((C.level j).Z : Set R2) :=
    ⟨hz.1,fun h ↦ hz.2 (Finset.mem_union.2 (Or.inr h))⟩
  have hA := (A.endPackets j).2.2.values_off.tendsto_at hzA
  obtain ⟨_hSmooth,hValues,_hJets⟩ := native_escaping_real_readout
    (fun n ↦ u (A.ordered.subsequence n)) (A.ordered.centre j) (C.level j).profile.limit
  have hC : Tendsto
      (fun n ↦ selectedBubbleWindowMap u A.ordered.subsequence (A.ordered.centre j) n z)
      atTop (𝓝 (realRead (C.level j).v z)) :=
    hValues.tendsto_at hzC
  have hUnique : realRead (A.endLimit j) z = realRead (C.level j).v z :=
    tendsto_nhds_unique hA hC
  exact ((A.endPackets j).2.1.eq_off hzA).trans
    (hUnique.trans ((C.level j).agrees z hzC).symm)

/-- The literal completed square of the supplied matched chain at the
same original ordered index. Only a case distinction at its existing zero
index is made. -/
def matchedLevelSquare (j : Fin (A.length+1)) : C(CI × CI, Target) :=
  if h : j = A.ordered.zeroIndex then C.central.strip.map
  else (C.level ⟨j,h⟩).strip.map

/-- The original output followed by the exact full input paths of the
supplied matched chain. -/
def matchedLevelChords : Fin (A.length+2) → C(CI, Target) :=
  Fin.cases o.val C.inPath

/-- Every original filled physical level is the same supplied matched
strip on the entire closed strip. Exceptional sets may differ and need
not be empty. No further selector or replacement level is chosen. -/
theorem filledLevel_eq_matchedLevelSquare (j : Fin (A.length+1)) :
    EqOn (A.filledLevel j) (stripMap (A.matchedLevelSquare C j)) Floer.closedStrip := by
  by_cases hj : j = A.ordered.zeroIndex
  · simpa only [filledLevel,matchedLevelSquare,hj,dite_true] using
      A.central_filled_eq_same_matched_strip C
  · simpa only [filledLevel,matchedLevelSquare,hj,dite_false] using
      A.escaping_filled_eq_same_matched_strip C ⟨j,hj⟩

/-- The same matched squares have the actual common coefficient labels;
the original analytic lower tracks and full maps are unchanged. -/
theorem matchedLevelSquare_labels (j : Fin (A.length+1)) (x : CI) :
    A.matchedLevelSquare C j (x,0) ∈ Low ∧
      A.matchedLevelSquare C j (x,1) ∈ Uret := by
  by_cases hj : j = A.ordered.zeroIndex
  · rw [matchedLevelSquare,dite_eq_left hj]
    exact ⟨selectedTrack_subset_movingCoefficientLower
      G edge hRef upper hUpper a WB forward x (C.central.strip.atLower x),
      C.central.strip.atUpper x⟩
  · rw [matchedLevelSquare,dite_eq_right hj]
    exact ⟨selectedTrack_subset_movingCoefficientLower
      G edge hRef upper hUpper a WB forward
        (if (C.level ⟨j,hj⟩).sign then chordFinish else chordStart)
        ((C.level ⟨j,hj⟩).strip.atLower x),
      (C.level ⟨j,hj⟩).strip.atUpper x⟩

/-- The deterministic same-chain coefficient squares and chord list
supply the exact complete-path input of continuous forest sewing. -/
theorem matchedLevelSquare_full_chord_readback (hMatch : C.Matched) :
    A.matchedLevelChords C 0 = o.val ∧
    A.matchedLevelChords C (Fin.last (A.length+1)) = i.val ∧
    (∀ j x,A.matchedLevelSquare C j (x,0) ∈ Low) ∧
    (∀ j x,A.matchedLevelSquare C j (x,1) ∈ Uret) ∧
    (∀ j t,A.matchedLevelSquare C j (0,t) =
      A.matchedLevelChords C j.castSucc t) ∧
    (∀ j t,A.matchedLevelSquare C j (1,t) =
      A.matchedLevelChords C j.succ t) := by
  have hStart : chordStart = (0 : CI) := Subtype.ext rfl
  have hFinish : chordFinish = (1 : CI) := Subtype.ext rfl
  have hIn (j : Fin (A.length+1)) :
      A.matchedLevelChords C j.succ = C.inPath j := rfl
  have hOut (j : Fin (A.length+1)) :
      A.matchedLevelChords C j.castSucc = C.outPath j := by
    refine Fin.cases hMatch.1.symm (fun k ↦ ?_) j
    rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl,hIn]
    exact hMatch.2.2 k
  have hMapOut (j : Fin (A.length+1)) (t : CI) :
      A.matchedLevelSquare C j (0,t) = C.outPath j t := by
    by_cases hj : j = A.ordered.zeroIndex
    · simpa only [matchedLevelSquare,MatchedLevelChain.outPath,dite_eq_left hj,hStart]
        using C.central.strip.atOutput t
    · simpa only [matchedLevelSquare,MatchedLevelChain.outPath,dite_eq_right hj,hStart]
        using (C.level ⟨j,hj⟩).strip.atOutput t
  have hMapIn (j : Fin (A.length+1)) (t : CI) :
      A.matchedLevelSquare C j (1,t) = C.inPath j t := by
    by_cases hj : j = A.ordered.zeroIndex
    · simpa only [matchedLevelSquare,MatchedLevelChain.inPath,dite_eq_left hj,hFinish]
        using C.central.strip.atInput t
    · simpa only [matchedLevelSquare,MatchedLevelChain.inPath,dite_eq_right hj,hFinish]
        using (C.level ⟨j,hj⟩).strip.atInput t
  exact ⟨rfl,(hIn (Fin.last A.length)).trans hMatch.2.1,
    fun j x ↦ (A.matchedLevelSquare_labels C j x).1,
    fun j x ↦ (A.matchedLevelSquare_labels C j x).2,
    fun j t ↦ (hMapOut j t).trans (DFunLike.congr_fun (hOut j).symm t),
    fun j t ↦ (hMapIn j t).trans (DFunLike.congr_fun (hIn j).symm t)⟩

/-- The signed square class is precisely the coefficient-view class of
the same original completed central or escaping strip. No free class
representative is inserted when packaging the matched squares. -/
theorem matchedLevelSquare_coefficient_class (j : Fin (A.length+1)) :
    signedSquareClass (stripLabels Low Uret) false true (A.matchedLevelSquare C j)
      (fun x ↦ (A.matchedLevelSquare_labels C j x).1)
      (fun x ↦ (A.matchedLevelSquare_labels C j x).2) =
      if h : j = A.ordered.zeroIndex then
        (coefficientView (fun q ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a WB forward q) C.central.strip).polygonClass
      else
        (coefficientView (fun _ ↦ selectedTrack_subset_movingCoefficientLower
          G edge hRef upper hUpper a WB forward
            (if (C.level ⟨j,h⟩).sign then chordFinish else chordStart))
          (C.level ⟨j,h⟩).strip.toContinuation).polygonClass := by
  by_cases hj : j = A.ordered.zeroIndex
  · rw [dite_eq_left hj,coefficientView_class_readback]
    simp only [matchedLevelSquare,dite_eq_left hj]
  · rw [dite_eq_right hj,coefficientView_class_readback]
    simp only [matchedLevelSquare,dite_eq_right hj,Strip.toContinuation_map]

end CylindricalBubbleAllSiteLevelReadback
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.filledLevel_eq_matchedLevelSquare
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelSquare_labels
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelSquare_full_chord_readback
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelSquare_coefficient_class
