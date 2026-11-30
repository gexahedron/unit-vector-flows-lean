module

public import JainFirst.LaurentPearl
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Class-refined PSS comparison and coefficient specialization

The geometric complexes are inputs. The forward and reverse PSS maps and their two
homotopies are supplied as degreewise maps, not as a structure containing an unproved
comparison theorem. `BoundaryIdentities` spells out all six required identities. They
must be proved for the actual counts, class by class, by the analytic PSS construction.

The results here construct the comparison from exactly those identities. Extension of
scalars preserves the homotopies, so even nonflat specializations give inverse maps on
cohomology. In particular one may use the relative character, its Laurent refinement,
or evaluation of the Laurent variable at one. This does not assert that tensoring
cohomology commutes with a nonflat base change.

For the application take `c = ComplexShape.up (ZMod 2)` and the coefficient ring to be
`AddMonoidAlgebra (ZMod 2) H₂(M,L)`. Even Maslov indices make all coefficient monomials
even. The analogous integral grading must incorporate the Maslov degree of each monomial.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped LaurentPolynomial TensorProduct ChangeOfRings

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.PSS

universe u

section Comparison

variable {R S : Type u} [CommRing R] [CommRing S] {ι : Type*} {c : ComplexShape ι}
  {P F : HomologicalComplex (ModuleCat.{u} R) c}

private instance extendScalars_additive (φ : R →+* S) :
    (ModuleCat.extendScalars φ).Additive where
  map_add {X Y f g} := by
    apply ModuleCat.ExtendScalars.hom_ext (f := φ)
    intro x
    change ((1 : S) ⊗ₜ[R, φ] (f x + g x) : (ModuleCat.extendScalars φ).obj Y) =
      (1 : S) ⊗ₜ[R, φ] f x + (1 : S) ⊗ₜ[R, φ] g x
    exact TensorProduct.tmul_add _ _ _

/-- The six explicit boundary identities for raw PSS maps and inverse homotopies.
The first two are chain-map equations, the next two give the homotopy degrees, and
the final two are the two inverse equations. The complexes already include `d² = 0`. -/
def BoundaryIdentities
    (f : ∀ i, P.X i ⟶ F.X i) (g : ∀ i, F.X i ⟶ P.X i)
    (hP : ∀ i j, P.X i ⟶ P.X j) (hF : ∀ i j, F.X i ⟶ F.X j) : Prop :=
  (∀ i j, f i ≫ F.d i j = P.d i j ≫ f j) ∧
  (∀ i j, g i ≫ P.d i j = F.d i j ≫ g j) ∧
  (∀ i j, ¬ c.Rel j i → hP i j = 0) ∧
  (∀ i j, ¬ c.Rel j i → hF i j = 0) ∧
  (∀ i, f i ≫ g i = dNext i hP + prevD i hP + 𝟙 (P.X i)) ∧
  (∀ i, g i ≫ f i = dNext i hF + prevD i hF + 𝟙 (F.X i))

variable (f : ∀ i, P.X i ⟶ F.X i) (g : ∀ i, F.X i ⟶ P.X i)
  (hP : ∀ i j, P.X i ⟶ P.X j) (hF : ∀ i j, F.X i ⟶ F.X j)
  (h : BoundaryIdentities f g hP hF)

/-- The forward PSS chain map obtained from its explicit boundary equation. -/
def forward : P ⟶ F where
  f := f
  comm' i j _ := h.1 i j

/-- The reverse PSS chain map obtained from its explicit boundary equation. -/
def reverse : F ⟶ P where
  f := g
  comm' i j _ := h.2.1 i j

/-- The raw class-refined inverse identities give an actual chain homotopy equivalence. -/
def comparison : HomotopyEquiv P F where
  hom := forward f g hP hF h
  inv := reverse f g hP hF h
  homotopyHomInvId :=
    { hom := hP
      zero := h.2.2.1
      comm := h.2.2.2.2.1 }
  homotopyInvHomId :=
    { hom := hF
      zero := h.2.2.2.1
      comm := h.2.2.2.2.2 }

/-- Ordinary scalar extension of a class-refined complex, without any flatness assumption. -/
abbrev specialize (φ : R →+* S) (C : HomologicalComplex (ModuleCat.{u} R) c) :=
  ((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj C

/-- All PSS inverse homotopies survive an arbitrary coefficient specialization. -/
def specializedComparison (φ : R →+* S) :
    HomotopyEquiv (specialize φ P) (specialize φ F) :=
  (ModuleCat.extendScalars φ).mapHomotopyEquiv (comparison f g hP hF h)

/-- PSS and reverse PSS induce mutually inverse isomorphisms on the specialized cohomology. -/
def specializedHomologyEquiv (φ : R →+* S) (i : ι) :
    (specialize φ P).homology i ≃ₗ[S] (specialize φ F).homology i :=
  ((specializedComparison f g hP hF h φ).toHomologyIso i).toLinearEquiv

/-- The forward and reverse PSS cohomology maps are a left inverse pair. -/
theorem specializedHomology_left_inv (φ : R →+* S) (i : ι)
    (x : (specialize φ P).homology i) :
    homologyMap (specializedComparison f g hP hF h φ).inv i
        (homologyMap (specializedComparison f g hP hF h φ).hom i x) = x :=
  (specializedHomologyEquiv f g hP hF h φ i).symm_apply_apply x

/-- The forward and reverse PSS cohomology maps are a right inverse pair. -/
theorem specializedHomology_right_inv (φ : R →+* S) (i : ι)
    (x : (specialize φ F).homology i) :
    homologyMap (specializedComparison f g hP hF h φ).hom i
        (homologyMap (specializedComparison f g hP hF h φ).inv i x) = x :=
  (specializedHomologyEquiv f g hP hF h φ i).apply_symm_apply x

end Comparison

section Weights

variable {Λ K : Type} [AddCommMonoid Λ] [Field K] [CharP K 2]
  {ι : Type*} {c : ComplexShape ι}
  {P F : HomologicalComplex (ModuleCat.{0} (AddMonoidAlgebra (ZMod 2) Λ)) c}
  (f : ∀ i, P.X i ⟶ F.X i) (g : ∀ i, F.X i ⟶ P.X i)
  (hP : ∀ i j, P.X i ⟶ P.X j) (hF : ∀ i j, F.X i ⟶ F.X j)
  (h : BoundaryIdentities f g hP hF)

/-- The precise additive PSS comparison with the relative-character coefficients used by
the parity-graded pearl computation. All analytic boundary identities remain explicit. -/
def weightedHomologyEquiv (w : Λ →+ Additive Kˣ) (i : ι) :
    (specialize (FloerCountData.weightSpecialization w) P).homology i ≃ₗ[K]
      (specialize (FloerCountData.weightSpecialization w) F).homology i :=
  specializedHomologyEquiv f g hP hF h (FloerCountData.weightSpecialization w) i

/-- Keeping the Laurent exponent gives the same comparison over weighted Laurent coefficients. -/
def laurentHomologyEquiv (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ) (i : ι) :
    (specialize (FloerCountData.weightedLaurentSpecialization w exponent) P).homology i
      ≃ₗ[K[T;T⁻¹]]
    (specialize (FloerCountData.weightedLaurentSpecialization w exponent) F).homology i :=
  specializedHomologyEquiv f g hP hF h
    (FloerCountData.weightedLaurentSpecialization w exponent) i

/-- On every class coefficient, setting `T = 1` in the Laurent PSS counts gives the
direct relative-character specialization, for maps and homotopies as well as differentials. -/
theorem evalOne_weightedCoefficient (w : Λ →+ Additive Kˣ) (exponent : Λ →+ ℤ)
    (a : AddMonoidAlgebra (ZMod 2) Λ) :
    LaurentPolynomial.eval₂ (RingHom.id K) 1
        (FloerCountData.weightedLaurentSpecialization w exponent a) =
      FloerCountData.weightSpecialization w a :=
  RingHom.congr_fun (FloerCountData.evalOne_comp_weightedLaurentSpecialization w exponent) a

end Weights

end JainFirst.PSS
