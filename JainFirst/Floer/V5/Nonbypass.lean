module

public import JainFirst.Floer.V5.GraphCountConstruction
import all JainFirst.Floer.V5.Counts
import all JainFirst.Floer.V4.Nonbypass
import all JainFirst.AInfinityCohomology

/-!
# Anti-bypass checks for the hybrid root

The strict-unit bar route uses the same intrinsic envelope as V4. Thus nonzero source
objects cannot map to zero and a zero unary mirror map cannot satisfy the torus comparison.
Zero mixed differentials with nonzero potential force an empty basis. Finally, strict
units on a nonzero source object rule out the all-zero binary-count construction.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

universe u v u' v' w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
  (U : C.StrictUnits) (W : B.StrictUnits) (T : O)
  [∀ X, Module.Finite k (Q.hom T X)]
  (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits W.toCohomologicalUnits)
  (hbar : ∀ X, U.toCohomologicalUnits.unitClass X ∈
    Set.range (TwoSidedBar.evaluateHomology C X T X))
  (hT : Function.Bijective (F.cohomologyMap T T))

include U W T hF hbar hT in
/-- Nonzero source endomorphisms cannot be sent to a zero MF object by the hybrid route. -/
theorem nontrivial_targetEnd_of_strictUnits_and_bar (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) :
    Nontrivial (B.HomCohomology (F.obj X) (F.obj X)) :=
  V4.nontrivial_targetEnd_of_exactCountExtension C B F T
    (exactCountExtension_of_strictUnits_and_bar C B F U W T hF hbar) hT X hX

include U W T hF hbar hT in
/-- A zero own-count unary mirror map cannot pass the generator comparison. -/
theorem cohomologyMap_ne_zero_of_strictUnits_and_bar (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : F.cohomologyMap X X ≠ 0 :=
  V4.cohomologyMap_ne_zero_of_exactCountExtension C B F T
    (exactCountExtension_of_strictUnits_and_bar C B F U W T hF hbar) hT X hX

omit [∀ X, Module.Finite k (Q.hom T X)] in
include U in
/-- The all-empty-positive-moduli fake has zero binary operations, which strict units
exclude on any object with nontrivial source cohomology. -/
theorem comp_ne_zero_of_strictUnits (X : O) (hX : Nontrivial (C.HomCohomology X X)) :
    C.m.comp X X X ≠ 0 := by
  intro hz
  have hzero (a : Q.hom X X) : a = 0 := by
    have h := U.unit_comp X X a
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply] at h
    exact h.symm
  have hcycles : Subsingleton (C.Cycles X X) :=
    ⟨fun a b ↦ Subtype.ext ((hzero a.val).trans (hzero b.val).symm)⟩
  let := hcycles
  exact (not_subsingleton_iff_nontrivial.mpr hX)
    ((C.cohomologyClass_surjective X X).subsingleton)

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {g : TorusPlacement E}
  (D : HybridFloerGeometry G g) [∀ X Y, Fintype (D.Generators X Y)]
  (P : CountPresentation D) (fR : RigidFiniteness D P)
  {R : Type} [CommRing R] [CharP R 2]
  (wR : HybridClass (G := G) (g := g) →+ Additive Rˣ) (X : V2.Label) (potential : R)

/-- With nonzero W, zero mixed matrices force an empty actual Morse/intersection basis.
As in V4 this uses a basis coefficient and needs no domain assumption on the ring. -/
theorem isEmpty_generators_of_zero_mixedDifferential
    (hpotential : potential ≠ 0) (hsquare : MixedScalarSquare D P fR wR X potential)
    (h₀ : mixedDifferential D P fR wR X 0 1 = 0)
    (h₁ : mixedDifferential D P fR wR X 1 0 = 0) :
    IsEmpty (D.Generators none (some X)) := by
  classical
  have he (p : ZMod 2) : IsEmpty (MixedGenerator D X p) := by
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
  refine ⟨fun x ↦ ?_⟩
  exact (he (D.degree none (some X) x)).false ⟨x, rfl⟩

end JainFirst.Floer.V5
