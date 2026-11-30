module

public import JainFirst.Floer.V6.GraphCountConstruction
public import JainFirst.Floer.V5_1.Nonbypass
import all JainFirst.Floer.V5_1.TransferGeneration
import all JainFirst.Floer.V4.Nonbypass
import all JainFirst.Floer.V5.Nonbypass
import all JainFirst.AInfinityCohomology

import all JainFirst.Floer.V6.Geometry
import all JainFirst.Floer.V6.Counts
import all JainFirst.Floer.V5.Cards.AlgebraCountBasis

/-!
# Non-bypass checks for the V6 reduction

Reuse the V5.1 intrinsic generation checks. Units on a nontrivial source exclude
zero binary operations; the same-count torus comparison and intrinsic generation
exclude a zero unary comparison or a zero target object. The final check uses the
actual mixed basis: zero strip matrices cannot square to a nonzero potential on
any nonempty free module. Each required hypothesis is displayed.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V6

universe u v u' v' w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
  (U : C.CohomologicalUnits) (UT : (twistedCategory C).CohomologicalUnits)
  (WT : (twistedCategory B).CohomologicalUnits) (T : O)
  (hF : V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B)
    (twistedFunctor C B F) UT WT)
  (hbar : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X))
  (hcorr : V5_1.FiniteBarCorrections C T)
  (hT : Function.Bijective (F.cohomologyMap T T))

include U UT WT T hF hbar hcorr hT in
/-- A nontrivial source object cannot have a zero target under the BF8 transfer route. -/
theorem nontrivial_targetEnd_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) :
    Nontrivial (B.HomCohomology (F.obj X) (F.obj X)) :=
  V4.nontrivial_targetEnd_of_exactCountExtension C B F T
    (V5_1.exactCountExtension_of_cohomologicalUnits C B F U UT WT T hF hbar hcorr) hT X hX

include U UT WT T hF hbar hcorr hT in
/-- A zero own unary comparison cannot satisfy generation and the torus comparison. -/
theorem cohomologyMap_ne_zero_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : F.cohomologyMap X X ≠ 0 :=
  V4.cohomologyMap_ne_zero_of_exactCountExtension C B F T
    (V5_1.exactCountExtension_of_cohomologicalUnits C B F U UT WT T hF hbar hcorr) hT X hX

include U in
/-- Cohomological units alone exclude zero binary counts on a nontrivial source object. -/
theorem comp_ne_zero_of_cohomologicalUnits (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : C.m.comp X X X ≠ 0 :=
  V5_1.comp_ne_zero_of_cohomologicalUnits C U X hX

/-- Empty-count strip matrices cannot satisfy a nonzero scalar square on a nonempty basis. -/
theorem isEmpty_generators_of_zero_mixedDifferential
    {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : DoubleTilt E}
    (D : Geometry G g) (P : CountPresentation D) (fR : RigidFiniteness D P)
    [∀ X Y, Fintype (D.Generators X Y)] {R : Type} [CommRing R] [CharP R 2]
    (wR : CountClass (G := G) (g := g) →+ Additive Rˣ)
    (X : V2.Label) (potential : R) (hpotential : potential ≠ 0)
    (hsquare : MixedScalarSquare D P fR wR X potential)
    (h₀ : V5.AlgebraFunctor.mixedDifferential D.Generators D.degree
      (ringCounts D P fR wR) none (some X) 0 1 = 0)
    (h₁ : V5.AlgebraFunctor.mixedDifferential D.Generators D.degree
      (ringCounts D P fR wR) none (some X) 1 0 = 0) :
    IsEmpty (D.Generators none (some X)) := by
  classical
  have he (p : ZMod 2) :
      IsEmpty (V5.AlgebraFunctor.MixedGenerator D.Generators D.degree none (some X) p) := by
    refine ⟨fun x ↦ ?_⟩
    fin_cases p
    · have h := congrArg (fun f ↦ (f (Finsupp.single x (1 : R))) x) hsquare.1
      rw [h₀, h₁] at h
      simp at h
      exact hpotential h.symm
    · have h := congrArg (fun f ↦ (f (Finsupp.single x (1 : R))) x) hsquare.2
      rw [h₀, h₁] at h
      simp at h
      exact hpotential h.symm
  exact ⟨fun x ↦ (he (D.degree none (some X) x)).false ⟨x, rfl⟩⟩

end JainFirst.Floer.V6
