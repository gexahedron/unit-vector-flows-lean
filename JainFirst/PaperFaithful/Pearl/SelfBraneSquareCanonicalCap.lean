module

public import JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
public import JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.RelativeEvaluation

/-! The ordinary relative class label obtained from the signed capped
square before applying the map to the common labelled complex. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open JainFirst.PaperFaithful.Pearl
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

variable {M ι : Type} [TopologicalSpace M] (L : ι → Set M) (j : ι)

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Ambient" => TopCat.of M
local notation "Pair" => (TopPair.ofSubset (X := Ambient) (L j))
local notation "CR" => (Pair).singularChainComplex Zₘ

variable (f : C(Square,M))
  (hLower : ∀ s : Interval, f (s,0) ∈ L j)
  (hUpper : ∀ s : Interval, f (s,1) ∈ L j)
  {outChord inChord : C(Interval,M)}
  {hOut0 : outChord 0 ∈ L j} {hOut1 : outChord 1 ∈ L j}
  {hIn0 : inChord 0 ∈ L j} {hIn1 : inChord 1 ∈ L j}
  (rOut : SelfChordReferenceCap (L j) outChord hOut0 hOut1)
  (rIn : SelfChordReferenceCap (L j) inChord hIn0 hIn1)

/-- The signed ambient two-chain of the physical caps and strip. -/
def selfBraneCappedAmbientChain : (Cₛ M).X 2 :=
  selfSquareChain rOut.map + selfSquareChain f - selfSquareChain rIn.map

private def selfBraneCappedSideChain : (Cₛ (L j)).X 1 :=
  capSides L j rOut + (selfPathChain (labelledHorizontalTrace L j f 0 hLower) -
    selfPathChain (labelledHorizontalTrace L j f 1 hUpper)) - capSides L j rIn

private theorem selfBraneCappedChains_class :
    closeSelfChordClass L j rOut rIn (selfBraneSquareClass L j f hLower hUpper) =
      PolygonClass.ofChains (X := Ambient) L (selfBraneCappedAmbientChain L j f rOut rIn)
        (PolygonClass.side (X := Ambient) L j 1 (selfBraneCappedSideChain L j f hLower hUpper rOut rIn)) := by
  simp only [closeSelfChordClass,selfBraneSquareClass,SelfChordReferenceCap.polygonClass,
    selfBraneCappedAmbientChain,selfBraneCappedSideChain,PolygonClass.ofChains,map_add,map_sub]
  abel

variable (hAtOut : ∀ t : Interval, f (0,t) = outChord t)
  (hAtIn : ∀ t : Interval, f (1,t) = inChord t)

include hAtOut hAtIn in
private theorem selfBraneCappedChains_boundary :
    PolygonClass.boundary (X := Ambient) L
      (PolygonClass.ofChains (X := Ambient) L (selfBraneCappedAmbientChain L j f rOut rIn)
        (PolygonClass.side (X := Ambient) L j 1 (selfBraneCappedSideChain L j f hLower hUpper rOut rIn))) = 0 := by
  rw [← selfBraneCappedChains_class]
  exact closeSelfChordClass_boundary L j rOut rIn _
    (selfBraneSquareClass_boundary L j f hLower hUpper hAtOut hAtIn hOut0 hOut1 hIn0 hIn1)

/-- Use the actual projected capped two-chain to define the ordinary
relative class, including every integral class component. -/
def selfBraneSquareCappedRelativeClass : ↥((Pair).singularHomology Zₘ 2) :=
  projectedCappedRelativeClass L j (selfBraneCappedAmbientChain L j f rOut rIn)
    (selfBraneCappedSideChain L j f hLower hUpper rOut rIn)
    (selfBraneCappedChains_boundary L j f hLower hUpper rOut rIn hAtOut hAtIn)

/-- This ordinary class has the specified projected capped chain as a
representative in cycles. -/
theorem selfBraneSquareCappedRelativeClass_rep :
    ∃ z : (CR).cycles 2, (CR).iCycles 2 z = ((Pair).singularChainComplexπ Zₘ).f 2
      (selfBraneCappedAmbientChain L j f rOut rIn) ∧
      (CR).homologyπ 2 z = selfBraneSquareCappedRelativeClass L j f hLower hUpper rOut rIn hAtOut hAtIn := by
  let z := projectedCappedCycle L j (selfBraneCappedAmbientChain L j f rOut rIn)
    (selfBraneCappedSideChain L j f hLower hUpper rOut rIn)
    (selfBraneCappedChains_boundary L j f hLower hUpper rOut rIn hAtOut hAtIn)
  exact ⟨z, projectedCappedCycle_iCycles L j _ _ _, rfl⟩

/-- The canonical ordinary class maps to the literal capped class
in the common labelled cone used by native counts. -/
theorem disc_selfBraneSquareCappedRelativeClass :
    PolygonClass.disc (X := Ambient) L j
      (selfBraneSquareCappedRelativeClass L j f hLower hUpper rOut rIn hAtOut hAtIn) =
      closeSelfChordClass L j rOut rIn (selfBraneSquareClass L j f hLower hUpper) := by
  unfold selfBraneSquareCappedRelativeClass
  rw [disc_projectedCappedRelativeClass]
  exact (selfBraneCappedChains_class L j f hLower hUpper rOut rIn).symm

end JainFirst.Floer
