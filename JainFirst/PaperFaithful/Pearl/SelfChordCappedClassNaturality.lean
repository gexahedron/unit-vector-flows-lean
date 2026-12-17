module

public import JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
public import JainFirst.PaperFaithful.Pearl.ProjectedCappedClassNaturality
import all JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps

/-! A projection acts on the genuine adjunction of the two chosen caps
and the strip, before taking the ordinary integral relative class. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {M N ι κ : Type} [TopologicalSpace M] [TopologicalSpace N]

local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem selfSquareChain_continuousMap (F : C(M,N)) (f : C(Square,M)) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) Zₘ).f 2 (selfSquareChain f) =
      selfSquareChain (F.comp f) := by
  unfold selfSquareChain
  rw [map_sub,chainComplexMap_squareSimplexChain,chainComplexMap_squareSimplexChain]
  rfl

variable (A : ι → Set M) (B : κ → Set N) (i : ι) (j : κ)
  (F : C(M,N)) (hF : MapsTo F (A i) (B j))
  (f : C(Square,M)) (g : C(Square,N))
  (fLower : ∀ s : Interval, f (s,0) ∈ A i) (fUpper : ∀ s : Interval, f (s,1) ∈ A i)
  (gLower : ∀ s : Interval, g (s,0) ∈ B j) (gUpper : ∀ s : Interval, g (s,1) ∈ B j)
  {uOut uIn : C(Interval,M)} {vOut vIn : C(Interval,N)}
  {huOut0 : uOut 0 ∈ A i} {huOut1 : uOut 1 ∈ A i}
  {huIn0 : uIn 0 ∈ A i} {huIn1 : uIn 1 ∈ A i}
  {hvOut0 : vOut 0 ∈ B j} {hvOut1 : vOut 1 ∈ B j}
  {hvIn0 : vIn 0 ∈ B j} {hvIn1 : vIn 1 ∈ B j}
  (rOut : SelfChordReferenceCap (A i) uOut huOut0 huOut1)
  (rIn : SelfChordReferenceCap (A i) uIn huIn0 huIn1)
  (sOut : SelfChordReferenceCap (B j) vOut hvOut0 hvOut1)
  (sIn : SelfChordReferenceCap (B j) vIn hvIn0 hvIn1)
  (hfOut : ∀ t : Interval, f (0,t) = uOut t) (hfIn : ∀ t : Interval, f (1,t) = uIn t)
  (hgOut : ∀ t : Interval, g (0,t) = vOut t) (hgIn : ∀ t : Interval, g (1,t) = vIn t)

/-- A map of pairs preserving the three actual square maps carries
the precise class of the capped strip to the precise target class. -/
theorem selfBraneSquareCappedRelativeClass_naturality
    (hf : F.comp f = g) (hOut : F.comp rOut.map = sOut.map) (hIn : F.comp rIn.map = sIn.map) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (TopCat.ofHom F) hF) Zₘ 2
      (selfBraneSquareCappedRelativeClass A i f fLower fUpper rOut rIn hfOut hfIn) =
      selfBraneSquareCappedRelativeClass B j g gLower gUpper sOut sIn hgOut hgIn := by
  unfold selfBraneSquareCappedRelativeClass
  refine JainFirst.PaperFaithful.Pearl.projectedCappedRelativeClass_naturality A B i j F hF _ _ _ _ _ _ ?_
  simp only [selfBraneCappedAmbientChain,map_add,map_sub,selfSquareChain_continuousMap,hf,hOut,hIn]

end JainFirst.Floer
