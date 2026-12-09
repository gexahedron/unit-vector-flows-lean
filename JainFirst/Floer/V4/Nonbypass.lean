module

public import JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V4.Envelope
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts

/-!
# Algebraic checks on the audit's fake instances

Zero mixed matrices with nonzero potential force both free modules to have no generators.
The intrinsic propagation theorem, on the other hand, takes nonzero source endomorphism
cohomology to nonzero target endomorphism cohomology. These are incompatible requirements
for the empty-count construction. The first lemma displays its needed
`potential ≠ 0` premise explicitly.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

universe u v u' v' w

/-- The intrinsic generator comparison prevents nonzero source objects mapping to zero. -/
theorem nontrivial_targetEnd_of_exactCountExtension
    {k : Type w} [CommRing k] [CharP k 2] {O : Type u} {O' : Type u'}
    {Q : ParityLinearQuiver.{u, v, w} k O}
    {Q' : ParityLinearQuiver.{u', v', w} k O'}
    (C : AInfinityCategory Q) (D : AInfinityCategory Q') (F : C.ParityFunctor D)
    (T : O) (hext : ExactCountExtension C D F T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) :
    Nontrivial (D.HomCohomology (F.obj X) (F.obj X)) := by
  let := hX
  obtain ⟨a, b, hab⟩ := exists_pair_ne (C.HomCohomology X X)
  exact ⟨⟨F.cohomologyMap X X a, F.cohomologyMap X X b,
    fun h ↦ hab ((cohomologyMap_bijective_of_exactCountExtension C D F T hext hT X X).1 h)⟩⟩

/-- A zero map on an actual nonzero source endomorphism group cannot pass the intrinsic
generator comparison. Thus zero own-count unary components cannot fake full faithfulness. -/
theorem cohomologyMap_ne_zero_of_exactCountExtension
    {k : Type w} [CommRing k] [CharP k 2] {O : Type u} {O' : Type u'}
    {Q : ParityLinearQuiver.{u, v, w} k O}
    {Q' : ParityLinearQuiver.{u', v', w} k O'}
    (C : AInfinityCategory Q) (D : AInfinityCategory Q') (F : C.ParityFunctor D)
    (T : O) (hext : ExactCountExtension C D F T)
    (hT : Function.Bijective (F.cohomologyMap T T)) (X : O)
    (hX : Nontrivial (C.HomCohomology X X)) : F.cohomologyMap X X ≠ 0 := by
  let := hX
  obtain ⟨a, b, hab⟩ := exists_pair_ne (C.HomCohomology X X)
  intro hz
  apply hab
  apply (cohomologyMap_bijective_of_exactCountExtension C D F T hext hT X X).1
  simp only [hz, LinearMap.zero_apply]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T P : O) (potential : R)

/-- With nonzero potential, two zero mixed differentials force empty chord modules.
This uses a basis coefficient, so it needs no integral-domain assumption on R. -/
theorem isEmpty_generators_of_zero_mixedDifferential
    (hpotential : potential ≠ 0) (hsquare : V3.MixedScalarSquare D fR w T P potential)
    (h₀ : V3.mixedDifferential D fR w T P 0 1 = 0)
    (h₁ : V3.mixedDifferential D fR w T P 1 0 = 0) :
    IsEmpty (D.Generators T P) := by
  classical
  have he (p : ZMod 2) : IsEmpty (V3.MixedGenerator D T P p) := by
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
  exact (he (D.degree T P x)).false ⟨x, rfl⟩

end JainFirst.Floer.V4
