module

public import JainFirst.PaperFaithful.Pearl.CappedSquareMaps
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import all JainFirst.PaperFaithful.Pearl.CappedSquareSource
import all JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
import all JainFirst.PaperFaithful.Pearl.SelfChordCappedClassNaturality
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps

/-! The canonical ordinary capped class is the image of the specified
subdivided source cycle. This lets fixed-chord homotopies act directly
on the ordinary pair. -/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open scoped unitInterval

namespace JainFirst.PaperFaithful.Pearl.CappedSquare

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {M ι : Type} [TopologicalSpace M] (L : ι → Set M) (j : ι)
  {gOut gIn : C(Interval,M)}
  {hOut₀ : gOut 0 ∈ L j} {hOut₁ : gOut 1 ∈ L j}
  {hIn₀ : gIn 0 ∈ L j} {hIn₁ : gIn 1 ∈ L j}
  (rOut : SelfChordReferenceCap (L j) gOut hOut₀ hOut₁)
  (rIn : SelfChordReferenceCap (L j) gIn hIn₀ hIn₁)

/-- Pushing forward the fixed source cycle gives the actual canonical
class of the chosen output cap, physical middle and input cap. -/
theorem gluedMap_relativeClass (f : C(Square,M))
    (hf₀ : ∀ s : Interval, f (s,0) ∈ L j) (hf₁ : ∀ s : Interval, f (s,1) ∈ L j)
    (hOut : ∀ t : Interval, f (0,t) = gOut t) (hIn : ∀ t : Interval, f (1,t) = gIn t) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of Square) (Y := TopCat.of M)
          (TopCat.ofHom (gluedMap rOut rIn f hOut hIn))
          (gluedMap_mapsTo_boundary rOut rIn f hOut hIn hf₀ hf₁)) Zₘ 2 relativeClass =
      selfBraneSquareCappedRelativeClass L j f hf₀ hf₁ rOut rIn hOut hIn := by
  unfold relativeClass selfBraneSquareCappedRelativeClass
  refine projectedCappedRelativeClass_naturality (fun _ : Unit ↦ boundary) L () j
    (gluedMap rOut rIn f hOut hIn) (gluedMap_mapsTo_boundary rOut rIn f hOut hIn hf₀ hf₁) _ _ _ _ _ _ ?_
  simp only [ambientChain,selfBraneCappedAmbientChain,map_add,map_sub,
    selfSquareChain_continuousMap,gluedMap_outputPiece,gluedMap_stripPiece,gluedMap_inputPiece]

/-- Equality of the physical maps induces equality of the ordinary
capped class with the same caps. -/
theorem cappedClass_congr {f g : C(Square,M)} (hfg : f = g)
    (hf₀ : ∀ s : Interval, f (s,0) ∈ L j) (hf₁ : ∀ s : Interval, f (s,1) ∈ L j)
    (hg₀ : ∀ s : Interval, g (s,0) ∈ L j) (hg₁ : ∀ s : Interval, g (s,1) ∈ L j)
    (hfo : ∀ t : Interval, f (0,t) = gOut t) (hfi : ∀ t : Interval, f (1,t) = gIn t)
    (hgo : ∀ t : Interval, g (0,t) = gOut t) (hgi : ∀ t : Interval, g (1,t) = gIn t) :
    selfBraneSquareCappedRelativeClass L j f hf₀ hf₁ rOut rIn hfo hfi =
      selfBraneSquareCappedRelativeClass L j g hg₀ hg₁ rOut rIn hgo hgi := by
  subst g
  rfl

/-- An actual continuous fixed-chord family preserves the ordinary
integral capped class with the chosen caps at both ends. -/
theorem cappedClass_eq_of_fixedChordFamily (F : Interval → C(Square,M)) (hF : Continuous F)
    (hF₀ : ∀ a s : Interval, F a (s,0) ∈ L j) (hF₁ : ∀ a s : Interval, F a (s,1) ∈ L j)
    (hOut : ∀ a t : Interval, F a (0,t) = gOut t)
    (hIn : ∀ a t : Interval, F a (1,t) = gIn t) :
    selfBraneSquareCappedRelativeClass L j (F 0) (hF₀ 0) (hF₁ 0) rOut rIn (hOut 0) (hIn 0) =
      selfBraneSquareCappedRelativeClass L j (F 1) (hF₀ 1) (hF₁ 1) rOut rIn (hOut 1) (hIn 1) := by
  let G (a : Interval) := gluedMap rOut rIn (F a) (hOut a) (hIn a)
  let H : (G 0).Homotopy (G 1) :=
    { toFun := fun q ↦ G q.1 q.2
      continuous_toFun := continuous_gluedMap_family rOut rIn F hF hOut hIn
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have hG (a : Interval) : MapsTo (G a) boundary (L j) :=
    gluedMap_mapsTo_boundary rOut rIn (F a) (hOut a) (hIn a) (hF₀ a) (hF₁ a)
  have hH := TopPair.ofSubsetHomotopy (X := TopCat.of Square) (Y := TopCat.of M)
    (B := boundary) (B' := L j) (g₀ := TopCat.ofHom (G 0)) (g₁ := TopCat.ofHom (G 1))
    H (fun a _ hq ↦ hG a hq)
  have hEq := ConcreteCategory.congr_hom (hH.congr_singularHomologyMap Zₘ 2) relativeClass
  exact (gluedMap_relativeClass L j rOut rIn (F 0) (hF₀ 0) (hF₁ 0) (hOut 0) (hIn 0)).symm.trans
    (hEq.trans (gluedMap_relativeClass L j rOut rIn (F 1) (hF₀ 1) (hF₁ 1) (hOut 1) (hIn 1)))

end JainFirst.PaperFaithful.Pearl.CappedSquare
