module

public import JainFirst.RelativeEvaluation
import all JainFirst.RelativeEvaluation

/-! The ordinary class of an actual capped two-chain is taken before
including it in the labelled cone. The representative cycle fixes the
class even when the cone map does not distinguish all ordinary classes. -/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000

variable {M ι : Type} [TopologicalSpace M] (L : ι → Set M) (j : ι)

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "Ambient" => TopCat.of M
local notation "pair" => TopPair.ofSubset (X := Ambient) (L j)
local notation "CR" => (pair).singularChainComplex Zₘ
local notation "incl" => (labelledInclusion Ambient L)

variable (c : (Cₛ M).X 2) (l : (Cₛ (L j)).X 1)
  (hZero : PolygonClass.boundary (X := TopCat.of M) L
    (PolygonClass.ofChains (X := TopCat.of M) L c
      (PolygonClass.side (X := TopCat.of M) L j 1 l)) = 0)

include hZero in
private theorem exists_projectedCappedCycle :
    ∃ z : (CR).cycles 2, (CR).iCycles 2 z = ((pair).singularChainComplexπ Zₘ).f 2 c ∧
      PolygonClass.disc (X := Ambient) L j ((CR).homologyπ 2 z) =
        PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l) := by
  rw [PolygonClass.boundary_ofChains] at hZero
  have hAmbient := congrArg (sndX incl 1) hZero
  rw [map_add,← ModuleCat.comp_apply (inrX incl 1),← ModuleCat.comp_apply (inlX incl 0 1 rfl),
    inrX_sndX,inlX_sndX incl 0 1 rfl] at hAmbient
  have h : (Cₛ M).d 2 1 c = (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 l) :=
    sub_eq_zero.mp (show (Cₛ M).d 2 1 c - (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 l) = 0
      by simpa using hAmbient)
  have hPair : (Cₛ M).d 2 1 c = ((pair).singularChainComplexShortComplex Zₘ).f.f 1 l := by
    rwa [← ModuleCat.comp_apply,PolygonClass.side_labelledInclusion] at h
  exact PolygonClass.disc_ofChains (X := Ambient) L j c l hPair

/-- The actual ordinary relative cycle obtained by projecting the
concrete capped ambient chain. -/
def projectedCappedCycle : (CR).cycles 2 :=
  Classical.choose (exists_projectedCappedCycle L j c l hZero)

/-- Its chain is the literal quotient projection of the capped chain. -/
theorem projectedCappedCycle_iCycles :
    (CR).iCycles 2 (projectedCappedCycle L j c l hZero) =
      ((pair).singularChainComplexπ Zₘ).f 2 c :=
  (Classical.choose_spec (exists_projectedCappedCycle L j c l hZero)).1

/-- The unique lift of this chain to cycles determines the ordinary
relative class for the full class-refined count. -/
def projectedCappedRelativeClass : ↥((pair).singularHomology Zₘ 2) :=
  (CR).homologyπ 2 (projectedCappedCycle L j c l hZero)

/-- Including this particular ordinary class recovers the same
capped labelled-cone class. -/
theorem disc_projectedCappedRelativeClass :
    PolygonClass.disc (X := Ambient) L j (projectedCappedRelativeClass L j c l hZero) =
      PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l) :=
  (Classical.choose_spec (exists_projectedCappedCycle L j c l hZero)).2

end JainFirst.PaperFaithful.Pearl
