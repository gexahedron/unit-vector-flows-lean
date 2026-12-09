module

public import JainFirst.PSSComparison
public import JainFirst.TrineCupCube
public import JainFirst.LocalFloerCohomology
public import Mathlib.Algebra.Homology.QuasiIso
import all JainFirst.LaurentPearl

/-!
# The precise source assertions used by the local pearl calculation

These propositions record assertions of the sources on their specified geometric
models. They are NOT theorems for arbitrary complexes or tables supplied as parameters.
The caller must construct and identify the source models before invoking an assertion.
No assertion is stored as a field of a data structure and none is introduced as a Lean
postulate. Every use of these propositions in a conditional proof remains an open input.

The sources have been read directly:

* Biran--Cornea, *Lagrangian topology and enumerative geometry*, Geometry & Topology
  16 (2012), 963--1052, the supplied 90-page journal PDF. Section 2 begins on PDF
  page 5. Sections 2.1--2.2 are on PDF pages 6--8, equation (9) and the beginning of
  Section 2.4.1 on PDF page 10, and equation (17) on PDF page 16.
* Buhovsky, arXiv:math/0608063v3, fetched from arXiv for this task, 22 PDF pages.
  The coefficient convention is on page 2. Theorems 4 and 5 are on pages 13 and 14.

BC12 assumes connected tame M, closed connected monotone L, and minimal Maslov number
at least two. Its F2 ground-ring branch requires no spin data; other ground rings use
orientation and a fixed spin structure. Its homological variable has degree -N_L.
Buhovsky's cohomological variable has degree N_L and his ground ring is F2. The source
statements do not include our native ambient 2-cocycle, chosen chord caps, or an assertion
that a class-refined geometric model agrees with our global datum. Those are AD04/AD05.

The source's differential, product, structural maps and canonical comparison are the
maps to which the following assertions must be applied. Supplying unrelated linear
maps with convenient properties is not a realization of a source assertion.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex MonoidalCategory TauCeti
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

/-- LI02, literature. The source's allowed class support is zero or positive Maslov index.
In particular a nonzero Maslov-zero class is not an allowed degree-zero coefficient. -/
def positiveDiscClasses {Λ : Type} [AddCommMonoid Λ] (maslov : Λ →+ ℤ) :
    AddSubmonoid Λ where
  carrier := {B | B = 0 ∨ 0 < maslov B}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro B C hB hC
    rcases hB with rfl | hB
    · simpa only [zero_add] using hC
    rcases hC with rfl | hC
    · simpa only [Set.mem_ofPred_eq, add_zero] using
        (Or.inr hB : B = 0 ∨ 0 < maslov B)
    exact Or.inr (by rw [map_add]; omega)

/-- LI02, literature. BC12's positive relative-class coefficient ring over F2. Mapping
this monoid into all disc classes realizes the subring denoted by tilde-Lambda-plus. -/
abbrev BC12PositiveCoefficients {Λ : Type} [AddCommMonoid Λ] (maslov : Λ →+ ℤ) :=
  AddMonoidAlgebra (ZMod 2) (positiveDiscClasses maslov)

/-- LI02, literature. The source's full relative-class coefficient ring, permitted in
Section 2.4.1. The grading of a monomial in class B is -maslov(B). -/
abbrev BC12ClassCoefficients (Λ : Type) [AddCommMonoid Λ] :=
  AddMonoidAlgebra (ZMod 2) Λ

/-- LI02, literature. The differential assertion of BC12 Section 2.2, before constructing
a chain complex. It is to be asserted for the differential counting the source's generic
Morse/metric/J pearly trajectories over its stated coefficient algebra. -/
def BC12DifferentialAssertion {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (d : V →ₗ[R] V) : Prop := d.comp d = 0

/-- LI02, literature. The structural-map part of BC12 Proposition 2.2.1. Here C is the
source pearl complex, M is its minimal complex H_*(L;F2) tensor the positive class ring,
and phi/psi are the source's structural maps. Both maps also induce Morse homology isomorphisms.
The minimal differential has positive
class coefficients; this additional condition is recorded by `BC12MinimalPositivity`.
The equality is phi after psi, as in the source; it is not psi after phi. -/
def BC12MinimalStructuralAssertion {R : Type} [CommRing R]
    {C M : ChainComplex (ModuleCat.{0} R) ℤ} (augmentation : R →+* ZMod 2)
    (phi : C ⟶ M) (psi : M ⟶ C) : Prop :=
  let classicalMap := (ModuleCat.extendScalars augmentation).mapHomologicalComplex
    (ComplexShape.down ℤ)
  (∀ i, Function.Bijective (homologyMap phi i)) ∧
    (∀ i, Function.Bijective (homologyMap psi i)) ∧
    (∀ i, Function.Bijective (homologyMap (classicalMap.map phi) i)) ∧
    (∀ i, Function.Bijective (homologyMap (classicalMap.map psi) i)) ∧ psi ≫ phi = 𝟙 M

/-- LI02, literature. Vanishing of the classical minimal differential, expressed by
specializing the positive class ring to its constant term. The actual module is
H_*(L;F2) tensor that ring and its Morse structural maps must also be identified. -/
def BC12MinimalPositivity {R : Type} [CommRing R]
    (augmentation : R →+* ZMod 2) (M : ChainComplex (ModuleCat.{0} R) ℤ) : Prop :=
  ∀ i j, (PSS.specialize augmentation M).d i j = 0

/-- LI03, literature. Equation (9) of BC12, on each monomial of the full relative-class
ring. The exponent is mu/N_L; BC12 grades the homological variable by -N_L. Over F2
one first constructs class-refined counts and then changes coefficients. -/
theorem BC12_characterSpecialization_monomial {Λ k : Type} [AddCommMonoid Λ]
    [Field k] [CharP k 2] (w : Λ →+ Additive kˣ) (exponent : Λ →+ ℤ) (B : Λ) :
    FloerCountData.weightedLaurentSpecialization w exponent
        (AddMonoidAlgebra.single B (1 : ZMod 2)) =
      AddMonoidAlgebra.single (exponent B) (Additive.toMul (w B) : kˣ).val := by
  simpa only [map_one, one_mul] using
    FloerCountData.weightedLaurentSpecialization_single w exponent B (1 : ZMod 2)

/-- LI06, literature. The homology conclusion stated in BC12 Section 2.4.1 for the
source's canonical comparison over Lambda or a K[H_2^D]-algebra. This asserts
bijectivity of the source comparison, without inventing a source chain-homotopy theorem.
Realization by native capped chord/PSS counts and twisting compatibility is AD05. -/
def BC12CanonicalComparisonAssertion {R : Type} [CommRing R]
    {P F : ChainComplex (ModuleCat.{0} R) ℤ} (sourcePSS : P ⟶ F) : Prop :=
  ∀ i, Function.Bijective (homologyMap sourcePSS i)

/-- AD04, adaptation. Buhovsky's cohomological coefficient ring. His paper uses this
ring with deg(T)=N_L, rather than the relative-class group ring used by the native task. -/
abbrev BuhovskyCoefficients := (ZMod 2)[T;T⁻¹]

/-- AD04, adaptation. The exact Leibniz identity of Buhovsky Theorem 4 for his three
source pearl complexes and product, regarded on their total modules. The total-module
notation avoids transport between equal integer sums. The maps must retain their source
degrees and filtration; a class-refined version is a separate adaptation. -/
def BuhovskyLeibnizAssertion {Vf Vg Vh : Type}
    [AddCommGroup Vf] [Module BuhovskyCoefficients Vf]
    [AddCommGroup Vg] [Module BuhovskyCoefficients Vg]
    [AddCommGroup Vh] [Module BuhovskyCoefficients Vh]
    (df : Vf →ₗ[BuhovskyCoefficients] Vf) (dg : Vg →ₗ[BuhovskyCoefficients] Vg)
    (dh : Vh →ₗ[BuhovskyCoefficients] Vh)
    (product : Vf →ₗ[BuhovskyCoefficients] Vg →ₗ[BuhovskyCoefficients] Vh) : Prop :=
  ∀ a b, dh (product a b) = product (df a) b + product a (dg b)

/-- AD04, adaptation. The first-page product identity in Buhovsky Theorem 5. `product`
is the product on his V1 after its specified identification with classical cohomology.
The equality is over F2. Twisted relative-class realization is not a source hypothesis
that may be silently omitted. -/
def BuhovskyFirstPageCupAssertion (L : TopCat.{0})
    (product : ∀ i j k : ℕ, i + j = k →
      SingularCohomologyOver (ZMod 2) L i →
        SingularCohomologyOver (ZMod 2) L j → SingularCohomologyOver (ZMod 2) L k) : Prop :=
  ∀ i j k h a b, product i j k h a b =
    L.singularCup (ZMod 2) (λ_ _).inv (λ_ _).hom i j k h a b

end JainFirst.PaperFaithful.Pearl
