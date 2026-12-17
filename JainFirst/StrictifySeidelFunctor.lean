module

public import JainFirst.ParityAInfinityFunctor
import all JainFirst.ParityAInfinityFunctor
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Unary isomorphisms and parity functor cohomology

A full parity A∞ functor with bijective unary maps induces bijections on Hom cohomology
in both parities. This uses the existing square-zero homology equivalence and does not
require a strict functor or vanishing higher components. In particular, the conclusion
will apply to Seidel's coordinate functor once its full functor equations are supplied.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.Seidel

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

/-- An invertible unary component of a parity A∞ functor induces an actual linear
equivalence on total Hom cohomology. -/
def homCohomologyEquiv (F : C.ParityFunctor D) (X Y : O)
    (hF : Function.Bijective (F.component.first X Y)) :
    C.HomCohomology X Y ≃ₗ[K] D.HomCohomology (F.obj X) (F.obj Y) :=
  (LinearEquiv.ofBijective (F.component.first X Y) hF).homologyEquiv
    (C.differential_sq X Y) (D.differential_sq (F.obj X) (F.obj Y))
    (LinearMap.ext (F.chain X Y))

/-- The cohomology equivalence has exactly the existing functor's cohomology map. -/
theorem homCohomologyEquiv_toLinearMap (F : C.ParityFunctor D) (X Y : O)
    (hF : Function.Bijective (F.component.first X Y)) :
    (homCohomologyEquiv F X Y hF).toLinearMap = F.cohomologyMap X Y := by
  unfold homCohomologyEquiv LinearEquiv.homologyEquiv ParityFunctor.cohomologyMap
  rfl

/-- A full parity functor with invertible unary component is bijective on Hom cohomology. -/
theorem cohomologyMap_bijective (F : C.ParityFunctor D) (X Y : O)
    (hF : Function.Bijective (F.component.first X Y)) :
    Function.Bijective (F.cohomologyMap X Y) := by
  rw [← homCohomologyEquiv_toLinearMap F X Y hF]
  exact (homCohomologyEquiv F X Y hF).bijective

/-- The same unary hypothesis gives bijectivity separately in each cohomological parity. -/
theorem cohomologyMapAt_bijective (F : C.ParityFunctor D) (X Y : O)
    (hF : Function.Bijective (F.component.first X Y)) (p : ZMod 2) :
    Function.Bijective (F.cohomologyMapAt X Y p) :=
  F.cohomologyMapAt_bijective X Y (cohomologyMap_bijective F X Y hF) p

end JainFirst.AInfinityCategory.Seidel
