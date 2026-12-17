module

public import JainFirst.CliffordQuantumJacobian
public import JainFirst.SmithCompletedClosedOpen
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorJacobian
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# Localization and completion of the normalized Clifford comparison

The algebraic length-zero map is an isomorphism before completion. At unit square roots
in characteristic two the entire Jacobian is supported at that one point. Localization
at the point and completion both preserve it, including its nilpotents.

The canonical map to the existing folded Koszul cohomology is bijective, and so is its
actual scalar extension `Floer.completedClosedOpen`. For a separately constructed torus
complex, the open inputs are its Jacobian identification, vanishing odd cohomology,
algebra compatibility of the closed-open map, and the generator normalization. None of
these geometric inputs is asserted unconditionally by this file.
-/

public noncomputable section

open CategoryTheory JainFirst.EquatorJacobian JainFirst.Floer

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {K ι : Type} [Field K]

local notation "S" => Laurent ι K

/-- Unit square roots imply the nonzero-weight hypothesis used by the algebraic map. -/
theorem nonzeroWeights_of_roots (roots : ι → Kˣ) {q : ι → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (i : ι) : q i ≠ 0 := by
  rw [← hroot i]
  exact pow_ne_zero _ (roots i).ne_zero

section Local

variable [CharP K 2] (roots : ι → Kˣ) {q : ι → K}
  (hroot : ∀ i, (roots i : K) ^ 2 = q i)

/-- The Jacobian quotient after localizing the Laurent ring at the chosen critical point. -/
abbrev LocalizedJacobian (roots : ι → Kˣ) (q : ι → K) :=
  letI : HasQuotient (Localization.AtPrime (criticalPointIdeal roots))
      (Ideal (Localization.AtPrime (criticalPointIdeal roots))) :=
    Ideal.instHasQuotient (R := Localization.AtPrime (criticalPointIdeal roots))
  Localization.AtPrime (criticalPointIdeal roots) ⧸
    (laurentCriticalIdeal q).map (algebraMap S (Localization.AtPrime (criticalPointIdeal roots)))

include hroot in
private theorem quotient_isUnit_of_notMem_pointIdeal (s : S)
    (hs : s ∉ criticalPointIdeal roots) :
    IsUnit (Ideal.Quotient.mk (laurentCriticalIdeal q) s) := by
  let := jacobian_isLocalRing roots hroot
  apply (IsLocalRing.notMem_maximalIdeal (R := LaurentJacobian q)).mp
  intro h
  rw [jacobian_maximalIdeal roots hroot] at h
  have hpre : ((criticalPointIdeal roots).map (Ideal.Quotient.mk (laurentCriticalIdeal q))).comap
      (Ideal.Quotient.mk (laurentCriticalIdeal q)) = criticalPointIdeal roots := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_of_le_left (laurentCriticalIdeal_le_criticalPointIdeal roots hroot)]
  apply hs
  rw [← hpre]
  exact h

private def localizedJacobianRingEquiv :
    LocalizedJacobian roots q ≃+* LaurentJacobian q :=
  localizedQuotientEquiv (criticalPointIdeal roots).primeCompl (laurentCriticalIdeal q)
    fun s ↦ quotient_isUnit_of_notMem_pointIdeal roots hroot s s.2

/-- Localization at the unique critical point preserves the full Jacobian algebra. -/
def jacobianLocalizationEquiv : LaurentJacobian q ≃ₐ[K] LocalizedJacobian roots q := by
  let f : LaurentJacobian q →ₐ[K] LocalizedJacobian roots q :=
    Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom K S
      (Localization.AtPrime (criticalPointIdeal roots))) Ideal.le_comap_map
  have he : (f : LaurentJacobian q → LocalizedJacobian roots q) =
      (localizedJacobianRingEquiv roots hroot).symm := by
    funext a
    apply (localizedJacobianRingEquiv roots hroot).injective
    rw [RingEquiv.apply_symm_apply]
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact localizedQuotientEquiv_mk _ _ _ s
  exact AlgEquiv.ofBijective f (by
    rw [he]
    exact (localizedJacobianRingEquiv roots hroot).symm.bijective)

/-- On representatives the localization equivalence is the canonical coefficient map. -/
@[simp] theorem jacobianLocalizationEquiv_mk (s : S) :
    jacobianLocalizationEquiv roots hroot (Ideal.Quotient.mk (laurentCriticalIdeal q) s) =
      Ideal.Quotient.mk ((laurentCriticalIdeal q).map
        (algebraMap S (Localization.AtPrime (criticalPointIdeal roots))))
        (algebraMap S (Localization.AtPrime (criticalPointIdeal roots)) s) := by
  simp only [jacobianLocalizationEquiv, AlgEquiv.ofBijective_apply,
    Ideal.quotient_map_mkₐ, IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The quantum presentation also identifies with the localized Jacobian as a `K`-algebra. -/
def localizedQuantumJacobianEquiv :
    SphereQuantumPresentation q ≃ₐ[K] LocalizedJacobian roots q :=
  (quantumJacobianEquiv (nonzeroWeights_of_roots roots hroot)).trans
    (jacobianLocalizationEquiv roots hroot)

/-- Translation exhibits the full nonreduced Jacobian as the square-zero-coordinate algebra. -/
def jacobianSquareZeroEquiv :
    LaurentJacobian q ≃ₐ[K] (MvPolynomial ι K ⧸ squareZeroIdeal ι K) :=
  (quantumJacobianEquiv (nonzeroWeights_of_roots roots hroot)).symm.trans
    (criticalQuotientEquiv (fun i ↦ (roots i : K)) q hroot)

/-- A Laurent coordinate corresponds to `εᵢ + λᵢ`, retaining its nilpotent part. -/
@[simp] theorem jacobianSquareZeroEquiv_coordinate (i : ι) :
    jacobianSquareZeroEquiv roots hroot (jacobianCoordinate q i) =
      Ideal.Quotient.mk (squareZeroIdeal ι K)
        (MvPolynomial.X i + MvPolynomial.C (roots i : K)) := by
  rw [jacobianSquareZeroEquiv, AlgEquiv.trans_apply,
    quantumJacobianEquiv_symm_coordinate]
  exact criticalQuotientEquiv_mk_X (fun i ↦ (roots i : K)) q hroot i

include hroot in
/-- A point class cannot map to the logarithmic derivative: its prescribed image is a
unit in the nonzero Jacobian, while the derivative class is zero. -/
theorem coordinate_ne_logarithmicDerivative [Fintype ι] (i : ι) :
    jacobianCoordinate q i ≠ Ideal.Quotient.mk (laurentCriticalIdeal q)
      ((laurentCoordinate (K := K) i).val * laurentPartial i (laurentPotential q)) := by
  let := (jacobian_isLocalRing roots hroot).toNontrivial
  rw [logarithmicDerivative_eq_zero]
  exact IsUnit.ne_zero (M₀ := LaurentJacobian q) (jacobianCoordinate_isUnit q i)

end Local

section Completion

variable [CharP K 2] [Fintype ι] (roots : ι → Kˣ) {q : ι → K}
  (hroot : ∀ i, (roots i : K) ^ 2 = q i)

/-- The normalized quantum presentation identifies with the completed Jacobian as a
`K`-algebra. The completion preserves the whole Artinian algebra, not just its residue field. -/
def completedQuantumJacobianEquiv :
    SphereQuantumPresentation q ≃ₐ[K] CompletedJacobian roots q :=
  (quantumJacobianEquiv (nonzeroWeights_of_roots roots hroot)).trans
    ((jacobianBaseChangeEquiv roots hroot).restrictScalars K)

/-- The completed algebra map sends each point class to the completed Laurent coordinate. -/
@[simp] theorem completedQuantumJacobianEquiv_pointClass (i : ι) :
    completedQuantumJacobianEquiv roots hroot (pointClass q i) =
      Ideal.Quotient.mk _ (algebraMap S (Completion roots)
        (laurentCoordinate (K := K) i : S)) := by
  change jacobianBaseChangeEquiv roots hroot
    (quantumJacobianEquiv (nonzeroWeights_of_roots roots hroot) (pointClass q i)) = _
  rw [quantumJacobianEquiv_pointClass, jacobianCoordinate, jacobianBaseChangeEquiv_mk]

end Completion

section Koszul

variable [CharP K 2] [Fintype ι] [DecidableEq ι] {q : ι → K}

/-- The explicit length-zero map into the EXISTING Koszul model. Multiplication is
represented on the Jacobian side, since the project's cohomology API is module valued. -/
def koszulLengthZero (hq : ∀ i, q i ≠ 0) (a : SphereQuantumPresentation q) :
    (koszulComplex ι q).homology 0 :=
  (koszulComplexHomologyZeroEquiv hq).symm (quantumToJacobian q a)

/-- Identifying the Koszul target with the Jacobian recovers the normalized algebra map. -/
@[simp] theorem identify_koszulLengthZero (hq : ∀ i, q i ≠ 0)
    (a : SphereQuantumPresentation q) :
    koszulComplexHomologyZeroEquiv hq (koszulLengthZero hq a) = quantumToJacobian q a :=
  (koszulComplexHomologyZeroEquiv hq).apply_symm_apply _

/-- The uncompleted map into the Koszul model is bijective, with no open COZero premise. -/
theorem koszulLengthZero_bijective (hq : ∀ i, q i ≠ 0) :
    Function.Bijective (koszulLengthZero hq) :=
  (koszulComplexHomologyZeroEquiv hq).symm.bijective.comp (quantumToJacobian_bijective hq)

/-- The explicit Koszul map satisfies the older generator-normalization card. -/
theorem cliffordLengthZeroNormalization_koszulLengthZero (hq : ∀ i, q i ≠ 0) :
    CliffordLengthZeroNormalization q (koszulComplex ι q) (koszulLengthZero hq)
      (koszulComplexHomologyZeroEquiv hq) := by
  intro i
  change koszulComplexHomologyZeroEquiv hq (koszulLengthZero hq (pointClass q i)) =
    jacobianCoordinate q i
  rw [identify_koszulLengthZero, quantumToJacobian_pointClass]

/-- The uncompleted premise of SmithComparison's Koszul completion theorem is discharged
for the canonical normalized map. The completed map is the existing scalar-extension map. -/
theorem completed_koszulLengthZero_bijective (roots : ι → Kˣ)
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) :
    Function.Bijective (completedClosedOpen roots (koszulComplex ι q)
      (koszulLengthZero (nonzeroWeights_of_roots roots hroot))) :=
  SmithComparison.completedClosedOpen_koszul_bijective roots hroot
    (nonzeroWeights_of_roots roots hroot) _
    (koszulLengthZero_bijective (nonzeroWeights_of_roots roots hroot))

/-- Over the intended algebraically closed coefficient field, every family of unit
weights admits a critical completion for which the canonical Koszul map is bijective. -/
theorem exists_completed_koszulLengthZero_bijective [IsAlgClosed K] (q : ι → Kˣ) :
    ∃ roots : ι → Kˣ, (∀ i, (roots i : K) ^ 2 = (q i : K)) ∧
      Function.Bijective (completedClosedOpen roots
        (koszulComplex ι (fun i ↦ (q i : K)))
        (koszulLengthZero (fun i ↦ (q i).ne_zero))) := by
  obtain ⟨roots, hroot⟩ := exists_unitSquareRoots q
  exact ⟨roots, hroot, completed_koszulLengthZero_bijective roots hroot⟩

/-- A geometric complex isomorphic to the computed Koszul model has the existing
`HasLaurentJacobian` property. The complex isomorphism is an explicit open geometric input. -/
theorem hasLaurentJacobian_of_koszulIso (hq : ∀ i, q i ≠ 0)
    (C : LaurentTorusComplex ι K) (model : C ≅ koszulComplex ι q) :
    HasLaurentJacobian C q :=
  (hasLaurentJacobian_koszulComplex hq).of_iso model.symm

end Koszul

section Geometric

variable {q : ι → K}

/-- Uncompleted geometric bijectivity from the older normalization card. The actual
cohomology identification and its compatibility with an algebra map are OPEN inputs. -/
theorem lengthZero_bijective_of_normalization (hq : ∀ i, q i ≠ 0)
    (C : LaurentTorusComplex ι K) (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify) : Function.Bijective co := by
  have hCO : ∀ i, COJac (pointClass q i) = jacobianCoordinate q i := fun i ↦
    (hAlg _).symm.trans (hNorm i)
  have he : co = identify.symm ∘ COJac := by
    funext a
    exact identify.injective (by simpa only [Function.comp_apply,
      LinearEquiv.apply_symm_apply] using hAlg a)
  rw [he]
  exact identify.symm.bijective.comp (closedOpen_bijective_of_normalization hq COJac hCO)

/-- The completed geometric map is bijective after the explicit Jacobian, odd vanishing,
algebra law and normalization inputs. There is no assumed uncompleted bijectivity. -/
theorem completed_lengthZero_bijective_of_normalization [CharP K 2] [Fintype ι]
    (roots : ι → Kˣ) (hroot : ∀ i, (roots i : K) ^ 2 = q i)
    (C : LaurentTorusComplex ι K) (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hNorm : CliffordLengthZeroNormalization q C co identify) :
    Function.Bijective (completedClosedOpen roots C co) :=
  completedClosedOpen_bijective roots hroot C co ⟨⟨identify⟩, hOdd⟩
    (lengthZero_bijective_of_normalization (nonzeroWeights_of_roots roots hroot)
      C co identify COJac hAlg hNorm)

end Geometric

end JainFirst.CliffordClosedOpen
