module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMatchedFilledLevelSquares
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-!
# The actual profile clocks of the same matched levels

The compactified level coordinate is the identity at the central level
and the appropriate constant endpoint on each escaping level. The actual
real profile clock is the original smooth movingBoundaryClock composed
with that coordinate; it is never replaced by the raw interval coordinate.

The dependent continuation pieces below retain the original central or
escaping strip, datum, lower track and complete paths. Only equal full
endpoint paths are reindexed. No equation, map, level or selector is chosen.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage
  ContinuationRemovable ContinuationEndWindowPassage ContinuationChordMatching
  ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval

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
local notation "SignedLower" => (fun plus : Bool ↦ Lret (ite (plus = true) chordFinish chordStart))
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
      (ite (plus = true) chordFinish chordStart))
    (fun _ : Bool ↦ NativeInterface.V2.BraneData.support (upperBrane edge hR s))
    (fun _ : Bool ↦ NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion
      edge (NativeCylindricalAdmissible.bufferedWindow W))
    u A.ordered δc δe B χ A.centralPunctures A.centralLimit)

local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a


/-- The literal central coordinate or escaping endpoint, according to
the sign already recorded by the supplied matched chain. -/
def matchedLevelCoordinate (j : Fin (A.length+1)) (q : CI) : CI :=
  if h : j = A.ordered.zeroIndex then q
  else if (C.level ⟨j,h⟩).sign then chordFinish else chordStart

/-- The actual real-valued interpolation clock of this same level. -/
def matchedLevelProfileClock (j : Fin (A.length+1)) : CI → ℝ :=
  movingBoundaryClock forward ∘ A.matchedLevelCoordinate C j

private theorem matchedLevelCoordinate_order_readback
    (j : Fin (A.length+1)) (q : CI) :
    A.matchedLevelCoordinate C j q =
      if j = A.ordered.zeroIndex then q
      else if A.ordered.zeroIndex < j then chordFinish else chordStart := by
  by_cases hj : j = A.ordered.zeroIndex
  · simp only [matchedLevelCoordinate,dite_eq_left hj,ite_eq_left hj]
  · simp only [matchedLevelCoordinate,dite_eq_right hj,ite_eq_right hj,
      C.level_sign,decide_eq_true_eq]

/-- Continuity and all consecutive/exterior compactified endpoint
identities follow from the retained ordering and its actual signs. -/
theorem matchedLevelCoordinate_data :
    (∀ j,Continuous (A.matchedLevelCoordinate C j)) ∧
    (∀ j : Fin A.length,
      A.matchedLevelCoordinate C j.castSucc chordFinish =
        A.matchedLevelCoordinate C j.succ chordStart) ∧
    A.matchedLevelCoordinate C 0 chordStart = chordStart ∧
    A.matchedLevelCoordinate C (Fin.last A.length) chordFinish = chordFinish := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    change Continuous (fun q : CI ↦ A.matchedLevelCoordinate C j q)
    by_cases hj : j = A.ordered.zeroIndex
    · simpa only [matchedLevelCoordinate,dite_eq_left hj] using
        (continuous_id' : Continuous (fun q : CI ↦ q))
    · simpa only [matchedLevelCoordinate,dite_eq_right hj] using
        (continuous_const : Continuous (fun _ : CI ↦
          if (C.level ⟨j,hj⟩).sign then chordFinish else chordStart))
  · intro j
    rw [A.matchedLevelCoordinate_order_readback C,
      A.matchedLevelCoordinate_order_readback C]
    simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> first | rfl | omega
  · rw [A.matchedLevelCoordinate_order_readback C]
    simp only [Fin.ext_iff,Fin.lt_def]
    change (if (0:ℕ) = A.ordered.zeroIndex.val then chordStart
      else if A.ordered.zeroIndex.val < 0 then chordFinish else chordStart) = chordStart
    split_ifs <;> first | rfl | omega
  · rw [A.matchedLevelCoordinate_order_readback C]
    have hBound : A.ordered.zeroIndex.val < A.length+1 := A.ordered.zeroIndex.isLt
    simp only [Fin.ext_iff,Fin.lt_def]
    change (if A.length = A.ordered.zeroIndex.val then chordFinish
      else if A.ordered.zeroIndex.val < A.length then chordFinish else chordStart) = chordFinish
    split_ifs <;> first | rfl | omega

/-- These are precisely the continuous real clocks and the two outer
and all inner clock equalities needed by the actual collar telescope. -/
theorem matchedLevelProfileClock_data :
    (∀ j,Continuous (A.matchedLevelProfileClock C j)) ∧
    (∀ j : Fin A.length,
      A.matchedLevelProfileClock C j.castSucc chordFinish =
        A.matchedLevelProfileClock C j.succ chordStart) ∧
    movingBoundaryClock forward chordStart =
      A.matchedLevelProfileClock C 0 chordStart ∧
    movingBoundaryClock forward chordFinish =
      A.matchedLevelProfileClock C (Fin.last A.length) chordFinish := by
  obtain ⟨hCont,hMatch,hStart,hFinish⟩ := A.matchedLevelCoordinate_data C
  exact ⟨fun j ↦ (continuous_movingBoundaryClock forward).comp (hCont j),
    fun j ↦ congrArg (movingBoundaryClock forward) (hMatch j),
    congrArg (movingBoundaryClock forward) hStart.symm,
    congrArg (movingBoundaryClock forward) hFinish.symm⟩

private def sameFullPaths
    {D : ContinuationData Ω} {lo : CI → Set Target}
    {x y x' y' : C(CI,Target)}
    (v : ContinuationStrip D lo (fun _ ↦ Uret) x y)
    (hx : x = x') (hy : y = y') :
    ContinuationStrip D lo (fun _ ↦ Uret) x' y' := by
  subst x'
  subst y'
  exact v

private theorem sameFullPaths_map
    {D : ContinuationData Ω} {lo : CI → Set Target}
    {x y x' y' : C(CI,Target)}
    (v : ContinuationStrip D lo (fun _ ↦ Uret) x y)
    (hx : x = x') (hy : y = y') :
    (sameFullPaths v hx hy).map = v.map := by
  subst x'
  subst y'
  rfl

/-- The exact original completed continuation piece, with its datum and
analytic lower track. The path changes are only equality transports to
the already supplied C.inPath and C.outPath. -/
def matchedLevelContinuationPiece (j : Fin (A.length+1)) :
    Σ D' : ContinuationData Ω, Σ lo : CI → Set Target,
      ContinuationStrip D' lo (fun _ ↦ Uret) (C.inPath j) (C.outPath j) :=
  if h : j = A.ordered.zeroIndex then
    ⟨K.family.data c,Lret,{
      map := C.central.strip.map
      atOutput := by
        intro t
        simpa only [MatchedLevelChain.outPath,dite_eq_left h] using C.central.strip.atOutput t
      atInput := by
        intro t
        simpa only [MatchedLevelChain.inPath,dite_eq_left h] using C.central.strip.atInput t
      atLower := C.central.strip.atLower
      atUpper := C.central.strip.atUpper
      smooth := C.central.strip.smooth
      equation := C.central.strip.equation
      finiteEnergy := C.central.strip.finiteEnergy }⟩
  else
    ⟨ContinuationData.ofStripData Aret,
      (fun _ ↦ SignedLower (C.level ⟨j,h⟩).sign),{
        map := (C.level ⟨j,h⟩).strip.toContinuation.map
        atOutput := by
          intro t
          simpa only [MatchedLevelChain.outPath,dite_eq_right h] using
            (C.level ⟨j,h⟩).strip.toContinuation.atOutput t
        atInput := by
          intro t
          simpa only [MatchedLevelChain.inPath,dite_eq_right h] using
            (C.level ⟨j,h⟩).strip.toContinuation.atInput t
        atLower := (C.level ⟨j,h⟩).strip.toContinuation.atLower
        atUpper := (C.level ⟨j,h⟩).strip.toContinuation.atUpper
        smooth := (C.level ⟨j,h⟩).strip.toContinuation.smooth
        equation := (C.level ⟨j,h⟩).strip.toContinuation.equation
        finiteEnergy := (C.level ⟨j,h⟩).strip.toContinuation.finiteEnergy }⟩

/-- The dependent native packaging has exactly the square already
identified with A.filledLevel on the full physical strip. -/
theorem matchedLevelContinuationPiece_map (j : Fin (A.length+1)) :
    (A.matchedLevelContinuationPiece C j).2.2.map = A.matchedLevelSquare C j := by
  by_cases hj : j = A.ordered.zeroIndex
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_left hj]
    simp only [matchedLevelSquare,dite_eq_left hj]
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_right hj]
    simp only [matchedLevelSquare,dite_eq_right hj,Strip.toContinuation_map]

/-- The analytic lower track of each same native piece is the literal
graph determined by its actual smooth profile clock. -/
theorem matchedLevelContinuationPiece_lower (j : Fin (A.length+1)) (q : CI) :
    (A.matchedLevelContinuationPiece C j).2.1 q =
      cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height
          (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile
          (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile
          (A.matchedLevelProfileClock C j q))
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) := by
  by_cases hj : j = A.ordered.zeroIndex
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_left hj]
    simp only [matchedLevelProfileClock,matchedLevelCoordinate,
      dite_eq_left hj,Function.comp_apply,movingLowerTrack,movingProfile]
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_right hj]
    simp only [matchedLevelProfileClock,matchedLevelCoordinate,
      dite_eq_right hj,Function.comp_apply,movingLowerTrack,movingProfile]

end CylindricalBubbleAllSiteLevelReadback
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelCoordinate_data
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelProfileClock_data
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelContinuationPiece_map
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteLevelReadback.matchedLevelContinuationPiece_lower
