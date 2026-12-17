module

public import JainFirst.PaperFaithful.Pearl.MixedHalfSquareCaps
public import JainFirst.PaperFaithful.Pearl.SelfChordCappedClassNaturality
public import JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.PaperFaithful.Pearl.MixedHalfSquareCaps
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.RelativeEvaluation
import all JainFirst.Native.BlockG2ClassSubdivision

/-! A fixed relative cycle for the square subdivided into the output
cap, the strip, and the reversed input cap. Its seam ends cancel as
integral chains. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Set TauCeti
open scoped unitInterval

namespace JainFirst.PaperFaithful.Pearl.CappedSquare

open Floer Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ

/-- The outer boundary of the compact capped source. -/
def boundary : Set Square :=
  {q | (q.1 = 0 ∨ q.1 = 1) ∨ (q.2 = 0 ∨ q.2 = 1)}

local notation "labels" => (fun _ : Unit ↦ boundary)
local notation "Space" => TopCat.of Square

/-- Reverse the longitudinal coordinate and keep the physical chord time. -/
def reverseLength : C(Square,Square) :=
  (⟨unitInterval.symm,unitInterval.continuous_symm⟩ : C(ChordInterval,ChordInterval)).prodMap
    (ContinuousMap.id _)

/-- The cap at the output occupies the first quarter of the source. -/
def outputPiece : C(Square,Square) := (halfSquare false).comp (halfSquare false)

/-- The physical strip occupies the second quarter. -/
def stripPiece : C(Square,Square) := (halfSquare false).comp (halfSquare true)

/-- The input cap occupies the right half in reversed longitude. -/
def inputPiece : C(Square,Square) := (halfSquare true).comp reverseLength

@[simp] theorem outputPiece_time (p : Square) : (outputPiece p).2 = p.2 := by rfl
@[simp] theorem stripPiece_time (p : Square) : (stripPiece p).2 = p.2 := by rfl
@[simp] theorem inputPiece_time (p : Square) : (inputPiece p).2 = p.2 := by rfl

private def outputSeam : C(ChordInterval,Square) :=
  (ContinuousMap.const _ (halfInterval false squareMidpoint)).prodMk (ContinuousMap.id _)

private def inputSeam : C(ChordInterval,Square) :=
  (ContinuousMap.const _ squareMidpoint).prodMk (ContinuousMap.id _)

private theorem output_lowerClosed (t : ChordInterval) : outputPiece (0,t) ∈ boundary := by
  left
  exact Or.inl (by simp [outputPiece,halfSquare])

private theorem input_upperClosed (t : ChordInterval) : inputPiece (0,t) ∈ boundary := by
  left
  exact Or.inr (by simp [inputPiece,halfSquare,reverseLength])

private theorem outputPiece_end (t : ChordInterval) : outputPiece (1,t) = outputSeam t := by
  apply Prod.ext
  · simp [outputPiece,halfSquare,outputSeam]
  · rfl

private theorem stripPiece_start (t : ChordInterval) : stripPiece (0,t) = outputSeam t := by
  apply Prod.ext
  · simp [stripPiece,halfSquare,outputSeam]
  · rfl

private theorem stripPiece_end (t : ChordInterval) : stripPiece (1,t) = inputSeam t := by
  apply Prod.ext
  · simp [stripPiece,halfSquare,inputSeam]
  · rfl

private theorem inputPiece_end (t : ChordInterval) : inputPiece (1,t) = inputSeam t := by
  apply Prod.ext
  · simp [inputPiece,halfSquare,reverseLength,inputSeam]
  · rfl

private theorem pieceLower (f : C(Square,Square)) (h : ∀ p, (f p).2 = p.2) (s : ChordInterval) :
    f (s,0) ∈ boundary :=
  Or.inr (Or.inl (h _))

private theorem pieceUpper (f : C(Square,Square)) (h : ∀ p, (f p).2 = p.2) (s : ChordInterval) :
    f (s,1) ∈ boundary :=
  Or.inr (Or.inr (h _))

private def pieceSideChains (f : C(Square,Square)) (h : ∀ p, (f p).2 = p.2) : (Cₛ boundary).X 1 :=
  selfPathChain (labelledHorizontalTrace labels () f 0 (pieceLower f h)) -
    selfPathChain (labelledHorizontalTrace labels () f 1 (pieceUpper f h))

/-- The actual subdivided source chain, with the input cap negatively
oriented in its own longitude. -/
def ambientChain : (Cₛ Square).X 2 :=
  selfSquareChain outputPiece + selfSquareChain stripPiece - selfSquareChain inputPiece

def sideChain : (Cₛ boundary).X 1 :=
  (pieceSideChains outputPiece outputPiece_time -
    selfPathChain (verticalBraneTrace labels () outputPiece 0 output_lowerClosed)) +
    pieceSideChains stripPiece stripPiece_time -
      (pieceSideChains inputPiece inputPiece_time -
        selfPathChain (verticalBraneTrace labels () inputPiece 0 input_upperClosed))

theorem closedChains :
    PolygonClass.boundary (X := Space) labels
      (PolygonClass.ofChains (X := Space) labels ambientChain
        (PolygonClass.side (X := Space) labels () 1 sideChain)) = 0 := by
  let o := selfBraneHalfSquareClass labels () outputPiece (pieceLower _ outputPiece_time)
    (pieceUpper _ outputPiece_time) true output_lowerClosed
  let m := selfBraneSquareClass labels () stripPiece (pieceLower _ stripPiece_time) (pieceUpper _ stripPiece_time)
  let i := selfBraneHalfSquareClass labels () inputPiece (pieceLower _ inputPiece_time)
    (pieceUpper _ inputPiece_time) true input_upperClosed
  have hEq : PolygonClass.ofChains (X := Space) labels ambientChain
      (PolygonClass.side (X := Space) labels () 1 sideChain) = o + m - i := by
    simp only [o,m,i,ambientChain,sideChain,pieceSideChains,selfBraneHalfSquareClass,chordEndSign,
      ite_true,one_zsmul,selfBraneSquareClass,selfBraneSideClass,PolygonClass.ofChains,
      map_add,map_sub,map_zero,zero_sub,map_neg]
    abel
  have hLowerL : outputSeam 0 ∈ boundary := Or.inr (Or.inl rfl)
  have hUpperL : outputSeam 1 ∈ boundary := Or.inr (Or.inr rfl)
  have hLowerR : inputSeam 0 ∈ boundary := Or.inr (Or.inl rfl)
  have hUpperR : inputSeam 1 ∈ boundary := Or.inr (Or.inr rfl)
  have hBo := selfBraneHalfSquareClass_boundary labels () outputPiece (pieceLower _ outputPiece_time)
    (pieceUpper _ outputPiece_time) true output_lowerClosed outputPiece_end hLowerL hUpperL
  have hBm := selfBraneSquareClass_boundary labels () stripPiece (pieceLower _ stripPiece_time)
    (pieceUpper _ stripPiece_time) stripPiece_start stripPiece_end hLowerL hUpperL hLowerR hUpperR
  have hBi := selfBraneHalfSquareClass_boundary labels () inputPiece (pieceLower _ inputPiece_time)
    (pieceUpper _ inputPiece_time) true input_upperClosed inputPiece_end hLowerR hUpperR
  change PolygonClass.boundary (X := Space) labels o = _ at hBo
  change PolygonClass.boundary (X := Space) labels m = _ at hBm
  change PolygonClass.boundary (X := Space) labels i = _ at hBi
  rw [hEq,map_sub,map_add,hBo,hBm,hBi]
  simp only [ite_true,one_zsmul]
  abel

/-- The fixed ordinary relative class of the subdivided capped source. -/
def relativeClass : ↥((TopPair.ofSubset (X := Space) boundary).singularHomology Zₘ 2) :=
  projectedCappedRelativeClass labels () ambientChain sideChain closedChains

end JainFirst.PaperFaithful.Pearl.CappedSquare
