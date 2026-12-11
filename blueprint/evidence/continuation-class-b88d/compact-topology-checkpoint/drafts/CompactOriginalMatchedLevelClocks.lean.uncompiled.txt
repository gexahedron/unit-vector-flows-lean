module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalMatchedFilledLevelSquares
public import Lean.Elab.Tactic.Omega

/-!
# Literal compact matched-level clocks and continuation pieces

The central compactified coordinate is the identity; each escaping
coordinate is its recorded endpoint. The fixed lower and upper labels
remain identical on every piece. The dependent continuation packaging
retains the same central or autonomous strip and changes its complete
chord paths only by the equalities already stored in the supplied chain.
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
set_option maxHeartbeats 4400000

local notation "CI" => ChordInterval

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

/-- The original central coordinate or the literal endpoint of the
escaping level recorded by this same matched chain. -/
def matchedLevelCoordinate (j : Fin (W.length+1)) (q : CI) : CI :=
  if h : j = W.ordered.zeroIndex then q
  else if (C.level ⟨j,h⟩).sign then chordFinish else chordStart

private theorem matchedLevelCoordinate_order_readback
    (j : Fin (W.length+1)) (q : CI) :
    W.matchedLevelCoordinate C j q =
      if j = W.ordered.zeroIndex then q
      else if W.ordered.zeroIndex < j then chordFinish else chordStart := by
  by_cases hj : j = W.ordered.zeroIndex
  · simp only [matchedLevelCoordinate,dite_eq_left hj,ite_eq_left hj]
  · simp only [matchedLevelCoordinate,dite_eq_right hj,ite_eq_right hj,
      C.level_sign,decide_eq_true_eq]

/-- Continuity, every adjacent clock identity, and both full exterior
clock identities come from the original order and recorded signs. -/
theorem matchedLevelCoordinate_data :
    (∀ j,Continuous (W.matchedLevelCoordinate C j)) ∧
    (∀ j : Fin W.length,
      W.matchedLevelCoordinate C j.castSucc chordFinish =
        W.matchedLevelCoordinate C j.succ chordStart) ∧
    W.matchedLevelCoordinate C 0 chordStart = chordStart ∧
    W.matchedLevelCoordinate C (Fin.last W.length) chordFinish = chordFinish := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    change Continuous (fun q : CI ↦ W.matchedLevelCoordinate C j q)
    by_cases hj : j = W.ordered.zeroIndex
    · simpa only [matchedLevelCoordinate,dite_eq_left hj] using
        (continuous_id' : Continuous (fun q : CI ↦ q))
    · simpa only [matchedLevelCoordinate,dite_eq_right hj] using
        (continuous_const : Continuous (fun _ : CI ↦
          if (C.level ⟨j,hj⟩).sign then chordFinish else chordStart))
  · intro j
    rw [W.matchedLevelCoordinate_order_readback C,
      W.matchedLevelCoordinate_order_readback C]
    simp only [Fin.ext_iff,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> first | rfl | omega
  · rw [W.matchedLevelCoordinate_order_readback C]
    simp only [Fin.ext_iff,Fin.lt_def]
    change (if (0:ℕ) = W.ordered.zeroIndex.val then chordStart
      else if W.ordered.zeroIndex.val < 0 then chordFinish else chordStart) = chordStart
    split_ifs <;> first | rfl | omega
  · rw [W.matchedLevelCoordinate_order_readback C]
    have hBound : W.ordered.zeroIndex.val < W.length+1 := W.ordered.zeroIndex.isLt
    simp only [Fin.ext_iff,Fin.lt_def]
    change (if W.length = W.ordered.zeroIndex.val then chordFinish
      else if W.ordered.zeroIndex.val < W.length then chordFinish else chordStart) = chordFinish
    split_ifs <;> first | rfl | omega

private def sameFullPaths
    {D' : ContinuationData Ω} {x y x' y' : C(CI,X)}
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') :
    ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) x' y' := by
  subst x'
  subst y'
  exact v

private theorem sameFullPaths_map
    {D' : ContinuationData Ω} {x y x' y' : C(CI,X)}
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') :
    (sameFullPaths v hx hy).map = v.map := by
  subst x'
  subst y'
  rfl

private theorem sameFullPaths_polygonClass
    {D' : ContinuationData Ω} {x y x' y' : C(CI,X)}
    (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) x y)
    (hx : x = x') (hy : y = y') :
    (sameFullPaths v hx hy).polygonClass = v.polygonClass := by
  subst x'
  subst y'
  rfl

/-- The literal completed strip at each level, with its original datum
and the exact full C.inPath/C.outPath. Both compact labels are fixed. -/
def matchedLevelContinuationPiece (j : Fin (W.length+1)) :
    Σ D' : ContinuationData Ω,
      ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) (C.inPath j) (C.outPath j) :=
  if h : j = W.ordered.zeroIndex then
    ⟨D,{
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
    ⟨ContinuationData.ofStripData
        (compactForestSignedEnd Pminus Pplus (C.level ⟨j,h⟩).sign),{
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

/-- The dependent packaging leaves the exact compactified map unchanged. -/
theorem matchedLevelContinuationPiece_map (j : Fin (W.length+1)) :
    (W.matchedLevelContinuationPiece C j).2.map = W.matchedLevelSquare C j := by
  by_cases hj : j = W.ordered.zeroIndex
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_left hj]
    simp only [matchedLevelSquare,dite_eq_left hj]
  · unfold matchedLevelContinuationPiece
    rw [dite_eq_right hj]
    simp only [matchedLevelSquare,dite_eq_right hj,Strip.toContinuation_map]

/-- Its class is exactly the original completed central or autonomous
strip class in the unchanged compact pair. -/
theorem matchedLevelContinuationPiece_polygonClass (j : Fin (W.length+1)) :
    (W.matchedLevelContinuationPiece C j).2.polygonClass =
      if h : j = W.ordered.zeroIndex then C.central.strip.polygonClass
      else (C.level ⟨j,h⟩).strip.polygonClass := by
  rw [ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass]
  simpa only [W.matchedLevelContinuationPiece_map C j] using
    (W.matchedLevelSquare_polygon_class C j)

end CompactForestLevelReadback
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelCoordinate_data
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece_map
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactForestLevelReadback.matchedLevelContinuationPiece_polygonClass
