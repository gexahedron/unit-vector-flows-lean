module

public import JainFirst.TwistedHigherShift
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexComparison
import all JainFirst.AInfinityCohomology

/-!
# Zero and shifted H⁰ morphisms for twisted complexes

The empty twisted complex has a unique cohomology morphism to and from each object.
If the differential is the twisted Hom differential, the parity of a cohomology
class is reindexed by shifting its endpoints.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}
  (TC : AInfinityCategory (homQuiver C)) (U : TC.CohomologicalUnits)

private theorem homCohomology_subsingleton {T S : C.OneSidedTwistedComplex}
    (h : Subsingleton (HomCochains T S)) : Subsingleton (TC.HomCohomology T S) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := TC.cohomologyClass_surjective T S a
  obtain ⟨y, rfl⟩ := TC.cohomologyClass_surjective T S b
  exact congrArg (TC.cohomologyClass T S)
    (Subtype.ext (@Subsingleton.elim _ h x.val y.val))

@[instance_reducible]
private def uniqueHomOfSubsingleton (A B : TC.CohomologyCategory U)
    (h : Subsingleton (HomCochains A.obj B.obj)) : Unique (A ⟶ B) := by
  letI := homCohomology_subsingleton TC h
  exact ⟨⟨0⟩, fun f ↦ Subtype.ext (Subsingleton.elim f.val _)⟩

/-- The empty complex is a zero object in the cohomology category of a unital structure
on the twisted Hom quiver. -/
theorem isZero_empty : IsZero (⟨empty C⟩ : TC.CohomologyCategory U) where
  unique_to B := ⟨uniqueHomOfSubsingleton TC U _ B ⟨fun f g ↦ by
    funext i
    exact i.elim0⟩⟩
  unique_from A := ⟨uniqueHomOfSubsingleton TC U A _ ⟨fun f g ↦ by
    funext i j
    exact j.elim0⟩⟩

/-- The twisted cohomology category has a zero object. -/
instance cohomologyHasZeroObject : HasZeroObject (TC.CohomologyCategory U) where
  zero := ⟨⟨empty C⟩, isZero_empty TC U⟩

omit [CharP K 2] in
private theorem homologyPiece_eq_type {M : Type v} [AddCommGroup M] [Module K M]
    (W : InternalGrading K M (ZMod 2)) {d e : Module.End K M} (he : d = e)
    (hdg : TauCeti.LinearMap.IsHomogeneous d W.piece W.piece (1 : ZMod 2))
    (heg : TauCeti.LinearMap.IsHomogeneous e W.piece W.piece (1 : ZMod 2))
    (hd : d ∘ₗ d = 0) (hₑ : e ∘ₗ e = 0) (p : ZMod 2) :
    ((W.homology hdg hd).piece p : Type v) = ((W.homology heg hₑ).piece p : Type v) := by
  subst e
  rfl

private theorem cohomologyGrading_eq_type {T S : C.OneSidedTwistedComplex}
    (h : TC.m.differential T S = homDifferential T S) (p : ZMod 2) :
    ((TC.cohomologyGrading T S).piece p : Type v) =
      ((homCohomologyGrading T S).piece p : Type v) :=
  homologyPiece_eq_type (homCochainGrading T S) h
    (TC.differential_isHomogeneous T S) (homDifferential_isHomogeneous T S)
    (TC.differential_sq T S) (homDifferential_sq T S) p

/-- In a unital realization with the twisted differential, shifting the two endpoints
gives the indicated H⁰ morphism space. -/
def cohomologyShiftedHomEquiv
    (h : ∀ T S, TC.m.differential T S = homDifferential T S)
    (A B : TC.CohomologyCategory U) (s t : ZMod 2) :
    (TC.cohomologyGrading A.obj B.obj).piece (0 + t - s) ≃
      ((⟨A.obj.shiftBy s⟩ : TC.CohomologyCategory U) ⟶ ⟨B.obj.shiftBy t⟩) :=
  (Equiv.cast (cohomologyGrading_eq_type TC (h A.obj B.obj) (0 + t - s))).trans <|
    (homCohomologyShiftEquiv A.obj B.obj s t 0).symm.toEquiv.trans <|
      (Equiv.cast (cohomologyGrading_eq_type TC (h (A.obj.shiftBy s) (B.obj.shiftBy t)) 0)).symm

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
