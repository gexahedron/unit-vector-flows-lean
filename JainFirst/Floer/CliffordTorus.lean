module

public import JainFirst.Floer.CliffordCompletion
public import JainFirst.Floer.SphereProduct
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Clifford torus and the length-zero normalization

The geometric torus is the product of the round equators. The coordinate
normalization of the length-zero map is recorded separately from its
bijectivity and the scalar-extension comparison.
-/

@[expose] public noncomputable section

open CategoryTheory JainFirst.EquatorJacobian

namespace JainFirst.Floer

/-- The Clifford torus in a finite product of round two-spheres. -/
def cliffordTorus (ι : Type) : Set (ι → UnitSphere) :=
  {x | ∀ i, (x i : Vec3) 2 = 0}

variable {k ι : Type} [Field k]

/-- Each nonzero sphere weight has a nonzero square root in the coefficient field. -/
theorem exists_cliffordMonodromy [IsAlgClosed k] (q : ι → kˣ) :
    ∃ roots : ι → kˣ, ∀ i, (roots i : k) ^ 2 = (q i : k) := by
  have h (i : ι) : ∃ u : kˣ, (u : k) ^ 2 = (q i : k) := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (q i : k) zero_lt_two
    have hz₀ : z ≠ 0 := fun e ↦ Units.ne_zero (q i) (by simpa [e] using hz.symm)
    exact ⟨Units.mk0 z hz₀, hz⟩
  choose roots hr using h
  exact ⟨roots, hr⟩

/-- The polynomial presentation of the twisted quantum algebra of the sphere product. -/
abbrev SphereQuantumPresentation (q : ι → k) :=
  MvPolynomial ι k ⧸ criticalIdeal q

/-- The length-zero normalization on the point classes in §3.2.
Smith, Proposition C.7 and Theorem C.8. In the prescribed presentations,
the image of the point class of factor `i` is the class of the Laurent coordinate. -/
def CliffordLengthZeroNormalization (q : ι → k) (C : LaurentTorusComplex ι k)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[Laurent ι k] LaurentJacobian q) : Prop :=
  ∀ i, identify (co (Ideal.Quotient.mk _ (MvPolynomial.X i))) =
    Ideal.Quotient.mk _ (laurentCoordinate (K := k) i : Laurent ι k)

/-- The comparison of completed geometric counts with termwise coefficient extension
in §3.2. Smith §4.2, Definition 2.10 and Appendix C. -/
def CompletedTorusBaseChange [Finite ι] (roots : ι → kˣ) (C : LaurentTorusComplex ι k)
    (completed : CochainComplex (ModuleCat (Completion roots)) (ZMod 2)) : Prop :=
  Nonempty (((periodicBaseChange (Laurent ι k) (Completion roots)).obj C) ≅ completed)

end JainFirst.Floer
