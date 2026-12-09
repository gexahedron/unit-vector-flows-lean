module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryCore
public import JainFirst.NativeInterface.V2.TriangleGauge
import JainFirst.StableExtractionReparametrize
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryCore
import all JainFirst.Floer.Disc

/-! An actual three-pointed source normalizes into the ordinary marked
core with its integral class and each physical evaluation preserved. -/

public noncomputable section

open Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary.Core

set_option backward.isDefEq.respectTransparency false

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- Cyclic orientation of three marked boundary points, expressed by a
holomorphic normalization. This also applies across the angular cut at one. -/
@[expose] def OrderedMarks (marks : Fin 3 ↪ discBoundary) : Prop :=
  ∃ f : DiscAutomorphism, ∀ i, f.toFun (marks i) = centerMarks i

/-- The orbit of a cyclically ordered actual marked map is an ordinary
binary core. The exhibited normalized map uses the inverse marking gauge. -/
@[expose] def ofMarked {B : IntegralTrineRelativeSecondHomology}
    (m : MarkedDisc (L := triangle) J 3 B) (hm : OrderedMarks m.mark) : Core J where
  relClass := B
  orbit := Quotient.mk _ m
  normalized := by
    obtain ⟨f, hmarks⟩ := hm
    let v : MarkedDisc (L := triangle) J 3 B :=
      ⟨m.map.reparametrize f.symm, (m.map.val.relClass_reparametrize f.symm).trans m.class_eq,
        centerMarks⟩
    refine ⟨v, ?_, rfl⟩
    symm
    apply Quotient.sound
    refine ⟨f, ?_, hmarks⟩
    intro z hz
    change m.map.val z = m.map.val (f.invFun (f.toFun z))
    rw [f.inverse.1 hz]

theorem ofMarked_eval {B : IntegralTrineRelativeSecondHomology}
    (m : MarkedDisc (L := triangle) J 3 B) (hm : OrderedMarks m.mark) (i : Fin 3) :
    (ofMarked m hm).eval i = m.map.val.eval (m.mark i) := rfl

/-- Read the actual ordered boundary point of a polygon source as a marked
point on the full closed disc. -/
@[expose] def domainMark (d : PolygonDomain 2) (i : Fin 3) : discBoundary :=
  ⟨d.puncture i, d.puncture_mem_discBoundary i⟩

/-- Reparametrize the actual marked map by the inverse triangle normalizer. -/
def ofOrdered (u : HolomorphicDisc triangleModel triangle J) (d : PolygonDomain 2) : Core J :=
  ofMap (u.reparametrize (triangleNormalizer d).symm)

theorem ofOrdered_relClass (u : HolomorphicDisc triangleModel triangle J) (d : PolygonDomain 2) :
    (ofOrdered u d).relClass = u.val.relClass := by
  rw [ofOrdered, ofMap_relClass]
  exact u.val.relClass_reparametrize (triangleNormalizer d).symm

theorem ofOrdered_eval (u : HolomorphicDisc triangleModel triangle J) (d : PolygonDomain 2)
    (i : Fin 3) : (ofOrdered u d).eval i = u.val.eval (domainMark d i) := by
  rw [ofOrdered, ofMap_eval]
  apply Subtype.ext
  change u.val ((triangleNormalizer d).invFun (normalizedTriangle.puncture i)) = u.val (d.puncture i)
  rw [triangleNormalizer_inv_puncture]

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary.Core
