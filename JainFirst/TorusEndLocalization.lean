module

public import JainFirst.TorusConeComparison
public import JainFirst.EquatorJacobianCompletion
public import JainFirst.Floer.Cards.TorusAlgebraBaseChange
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import all JainFirst.MatrixFactorizationDG

/-! # Localizing the one-object Laurent comparison at the critical point -/

public noncomputable section
open CategoryTheory TauCeti

namespace JainFirst

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace EquatorJacobian

variable {k ι : Type} [Field k] [CharP k 2] (roots : ι → kˣ) {q : ι → k}
  (hroot : ∀ i, (roots i : k) ^ 2 = q i)
local notation "S" => Laurent ι k
local notation "𝔪" => criticalPointIdeal roots
local notation "J" => laurentCriticalIdeal q
include hroot

/-- Every denominator outside the critical point is already a unit modulo
the Jacobian ideal. This needs no completion of the coefficient ring. -/
theorem denominator_unit (s : (𝔪).primeCompl) :
    IsUnit (Ideal.Quotient.mk J (s : S)) := by
  let := jacobian_isLocalRing roots hroot
  by_contra h
  have hm : Ideal.Quotient.mk J (s : S) ∈ IsLocalRing.maximalIdeal (LaurentJacobian q) :=
    (IsLocalRing.mem_maximalIdeal _).mpr h
  rw [jacobian_maximalIdeal roots hroot] at hm
  have hs : (s : S) ∈ ((𝔪).map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) := hm
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hs
  change (s : S) ∈ 𝔪 ⊔ RingHom.ker (Ideal.Quotient.mk J) at hs
  rw [Ideal.mk_ker, sup_eq_left.mpr (laurentCriticalIdeal_le_criticalPointIdeal roots hroot)] at hs
  exact s.property hs

/-- Exact localization of a Hom complex localizes its homology. Once the
Jacobian ideal annihilates that homology, the localization map is bijective. -/
theorem endLocalization_bijective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module S M] [Module S N] (f : M →ₗ[S] N) [IsLocalizedModule (𝔪).primeCompl f]
    (ann : J ≤ RingHom.ker (algebraMap S (Module.End S M))) : Function.Bijective f := by
  let action := Ideal.Quotient.lift J (algebraMap S (Module.End S M)) ann
  have units (s : (𝔪).primeCompl) : IsUnit (algebraMap S (Module.End S M) (s : S)) :=
    (denominator_unit roots hroot s).map action
  let : IsLocalizedModule (𝔪).primeCompl (LinearMap.id : M →ₗ[S] M) :=
    { map_units := units
      surj := fun y => ⟨⟨y, 1⟩, by simp⟩
      exists_of_eq := fun {x y} h => ⟨1, by simpa using h⟩ }
  let e := IsLocalizedModule.linearEquiv (𝔪).primeCompl (LinearMap.id : M →ₗ[S] M) f
  have he : (⇑e) = f := funext fun x => IsLocalizedModule.linearEquiv_apply _ _ f x
  rw [← he]
  exact e.bijective

end EquatorJacobian

open EquatorJacobian

section CoefficientAction

variable {k R S : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R] [CommRing S]
  {w : R} (E : TauCeti.MatrixFactorization R w)
local notation "B" => (MatrixFactorization.dgCategoryOver (K := k) (w := w)).toAInfinity

/-- The scalar action on a Hom class comes from multiplying its representing
matrix cochain by the image of the same scalar. -/
def MatrixFactorization.IsCoefficientAction (f : S →+* R) [Module S ((B).HomCohomology E E)] : Prop :=
  ∀ (s : S) (z : (B).Cycles E E), ∃ z' : (B).Cycles E E,
    z'.val = f s • (show (MatrixFactorization.dgQuiver w).hom E E from z.val) ∧
    (B).cohomologyClass E E z' = s • (B).cohomologyClass E E z

end CoefficientAction

variable {k O ι : Type} [Field k] [CharP k 2] [Fintype ι]
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q) (T : O)
  (roots : ι → kˣ) (q : ι → k)

local notation "S" => Laurent ι k
local notation "CT" => torusRestriction C T
local notation "B" => (MatrixFactorization.dgCategoryOver (K := k) (w := laurentPotential q)).toAInfinity
local notation "BR" => (MatrixFactorization.dgCategoryOver (K := k) (w := localPotential roots q)).toAInfinity

/-- Each logarithmic derivative of W times a cycle is a boundary in the
Laurent matrix Hom complex. The differentiated matrix homotopies supply
these boundaries after identifying the geometric torus factorization in matrix coordinates. -/
def MatrixFactorization.HasDerivativeBoundaries (E : TauCeti.MatrixFactorization S (laurentPotential q)) : Prop :=
  ∀ (i : ι) (z : (B).Cycles E E),
    logarithmicEquation q i • (show (MatrixFactorization.dgQuiver (laurentPotential q)).hom E E from z.val) ∈
      LinearMap.range ((B).m.differential E E)

theorem MatrixFactorization.jacobian_annihilates_of_boundaries
    (E : TauCeti.MatrixFactorization S (laurentPotential q)) [Module S ((B).HomCohomology E E)]
    (action : MatrixFactorization.IsCoefficientAction (k := k) E (RingHom.id S))
    (boundaries : MatrixFactorization.HasDerivativeBoundaries q E) :
    laurentCriticalIdeal q ≤ RingHom.ker (algebraMap S (Module.End S ((B).HomCohomology E E))) := by
  rw [laurentCriticalIdeal_eq_span_logarithmic, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  change algebraMap S (Module.End S ((B).HomCohomology E E)) (logarithmicEquation q i) = 0
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := (B).cohomologyClass_surjective E E x
  change logarithmicEquation q i • (B).cohomologyClass E E z = 0
  obtain ⟨z', hz', ha⟩ := action (logarithmicEquation q i) z
  calc
    _ = (B).cohomologyClass E E z' := ha.symm
    _ = (B).cohomologyClass E E 0 := ((B).cohomologyClass_eq_iff E E z' 0).mpr (by
      change z'.val - 0 ∈ _
      rw [sub_zero, hz']
      exact boundaries i z)
    _ = 0 := map_zero _

/-- Smith's full torus functor and its coefficient change. The native
comparison must identify the localized Hom map and the derivatives acting
trivially on its Laurent source. The square uses the unary maps of the
two specified full functors on this single object. -/
def OneObjectLocalization : Prop :=
  ∃ (F : (CT).ParityFunctor B) (FR : (CT).ParityFunctor BR),
    Function.Bijective (F.cohomologyMap () ()) ∧
    let H := (B).HomCohomology (F.obj ()) (F.obj ())
    let HR := (BR).HomCohomology (FR.obj ()) (FR.obj ())
    ∃ m : Module S H, letI := m
    ∃ mr : Module S HR, letI := mr
    MatrixFactorization.IsCoefficientAction (k := k) (F.obj ()) (RingHom.id S) ∧
    MatrixFactorization.IsCoefficientAction (k := k) (FR.obj ()) (laurentToLocalPolynomial roots) ∧
    ∃ f : H →ₗ[S] HR, IsLocalizedModule (criticalPointIdeal roots).primeCompl f ∧
      MatrixFactorization.HasDerivativeBoundaries q (F.obj ()) ∧
      (∀ x, f (F.cohomologyMap () () x) = FR.cohomologyMap () () x)

theorem OneObjectLocalization.localModel (h : OneObjectLocalization C T roots q)
    (hroot : ∀ i, (roots i : k) ^ 2 = q i) :
    ∃ F : (CT).ParityFunctor BR, Function.Bijective (F.cohomologyMap () ()) := by
  obtain ⟨F, FR, hF, m, mr, action, _, f, hf, boundaries, square⟩ := h
  let := m
  let := mr
  let := hf
  have ann := MatrixFactorization.jacobian_annihilates_of_boundaries q (F.obj ()) action boundaries
  have e : (⇑f) ∘ (⇑(F.cohomologyMap () ())) = FR.cohomologyMap () () := funext square
  exact ⟨FR, e ▸ ((endLocalization_bijective roots hroot f ann).comp hF)⟩

end JainFirst
