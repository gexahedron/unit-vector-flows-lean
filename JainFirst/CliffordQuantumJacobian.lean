module

public import JainFirst.Floer.CliffordTorus
import all JainFirst.EquatorJacobian

/-!
# The polynomial quantum presentation and the equator Jacobian

The algebra in Smith's Proposition C.7 for a product of spheres is valid over every field:
if all weights are nonzero, `K[xᵢ]/(xᵢ² - qᵢ)` is isomorphic as a `K`-algebra to the Laurent
Jacobian of `∑ (zᵢ + qᵢ/zᵢ)`. The map sends `xᵢ` to `zᵢ`, also equal to `qᵢ/zᵢ` in the
quotient. No characteristic, square-root, finiteness, or Morse hypothesis is needed here.

`SphereQuantumPresentation` is the existing polynomial presentation, not a definition of
geometric quantum cohomology by sphere counts. For a separately constructed quantum algebra,
the final theorem explicitly takes its presentation and the divisor normalization.

The logarithmic derivative is the DIFFERENCE of the two divisor contributions. It vanishes
in the Jacobian, whereas the image of a point class is a unit. Thus the statement that the
point class maps to the logarithmic derivative would be false, including in characteristic
two. The geometric divisor-disc formula is treated separately in `CliffordDivisorCounts`.
-/

public noncomputable section

open MvPolynomial
open JainFirst.EquatorJacobian JainFirst.Floer

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {K ι : Type} [Field K]

local notation "P" => MvPolynomial ι K
local notation "S" => Laurent ι K

/-- The point class of one factor in the polynomial quantum presentation. -/
def pointClass (q : ι → K) (i : ι) : SphereQuantumPresentation q :=
  Ideal.Quotient.mk (criticalIdeal q) (X i)

/-- The Laurent coordinate in the Jacobian quotient. -/
def jacobianCoordinate (q : ι → K) (i : ι) : LaurentJacobian q :=
  Ideal.Quotient.mk (laurentCriticalIdeal q) (laurentCoordinate (K := K) i : S)

/-- The relation of the polynomial quantum presentation. -/
theorem pointClass_sq (q : ι → K) (i : ι) :
    pointClass q i ^ 2 = algebraMap K (SphereQuantumPresentation q) (q i) := by
  change Ideal.Quotient.mk (criticalIdeal q) (X i) ^ 2 =
    Ideal.Quotient.mk (criticalIdeal q) (C (q i))
  rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- The canonical map from the polynomial quantum presentation to the Laurent Jacobian. -/
def quantumToJacobian (q : ι → K) : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q :=
  Ideal.quotientMapₐ (laurentCriticalIdeal q) (IsScalarTower.toAlgHom K P S)
    (by exact Ideal.le_comap_map)

/-- On polynomial representatives the comparison is the canonical Laurent inclusion. -/
@[simp] theorem quantumToJacobian_mk (q : ι → K) (p : P) :
    quantumToJacobian q (Ideal.Quotient.mk (criticalIdeal q) p) =
      Ideal.Quotient.mk (laurentCriticalIdeal q) (algebraMap P S p) :=
  by
    simp only [quantumToJacobian, Ideal.quotient_map_mkₐ,
      IsScalarTower.toAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk]

/-- The comparison has Smith's positive-hemisphere normalization. -/
@[simp] theorem quantumToJacobian_pointClass (q : ι → K) (i : ι) :
    quantumToJacobian q (pointClass q i) = jacobianCoordinate q i := by
  simp [pointClass, jacobianCoordinate]

private theorem laurentToPolynomial_mk (q : ι → K) (hq : ∀ i, q i ≠ 0) (p : P) :
    laurentToPolynomialQuotient q hq
      (Ideal.Quotient.mk (laurentCriticalIdeal q) (algebraMap P S p)) =
        Ideal.Quotient.mk (criticalIdeal q) p :=
  localizedQuotientEquiv_mk (variableDenominators ι K) (criticalIdeal q) _ p

/-- The canonical polynomial-to-Laurent map is bijective for nonzero weights. -/
theorem quantumToJacobian_bijective {q : ι → K} (hq : ∀ i, q i ≠ 0) :
    Function.Bijective (quantumToJacobian q) := by
  have he : (quantumToJacobian q : SphereQuantumPresentation q → LaurentJacobian q) =
      (laurentToPolynomialQuotient q hq).symm := by
    funext a
    apply (laurentToPolynomialQuotient q hq).injective
    rw [RingEquiv.apply_symm_apply]
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact laurentToPolynomial_mk q hq p
  rw [he]
  exact (laurentToPolynomialQuotient q hq).symm.bijective

/-- The algebraic part of Proposition C.7 for a sphere product, in every characteristic. -/
def quantumJacobianEquiv {q : ι → K} (hq : ∀ i, q i ≠ 0) :
    SphereQuantumPresentation q ≃ₐ[K] LaurentJacobian q :=
  AlgEquiv.ofBijective (quantumToJacobian q) (quantumToJacobian_bijective hq)

/-- The algebra equivalence sends a point class to the Laurent coordinate. -/
@[simp] theorem quantumJacobianEquiv_pointClass {q : ι → K} (hq : ∀ i, q i ≠ 0) (i : ι) :
    quantumJacobianEquiv hq (pointClass q i) = jacobianCoordinate q i :=
  quantumToJacobian_pointClass q i

/-- The inverse equivalence sends a Laurent coordinate back to the point class. -/
@[simp] theorem quantumJacobianEquiv_symm_coordinate {q : ι → K}
    (hq : ∀ i, q i ≠ 0) (i : ι) :
    (quantumJacobianEquiv hq).symm (jacobianCoordinate q i) = pointClass q i := by
  rw [← quantumJacobianEquiv_pointClass hq i, AlgEquiv.symm_apply_apply]

/-- Both toric divisors of a factor represent the same point class: their universal
disc contributions are equal modulo the logarithmic equation. This holds in every
characteristic; the minus sign belongs in the relation, not in either divisor image. -/
theorem jacobianCoordinate_eq_inverseWeight (q : ι → K) (i : ι) :
    jacobianCoordinate q i = Ideal.Quotient.mk (laurentCriticalIdeal q)
      (algebraMap K S (q i) * ((laurentCoordinate (K := K) i)⁻¹).val) := by
  rw [jacobianCoordinate, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change logarithmicEquation q i ∈ laurentCriticalIdeal q
  rw [laurentCriticalIdeal_eq_span_logarithmic]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- The logarithmic derivative vanishes in the Jacobian quotient. -/
theorem logarithmicDerivative_eq_zero [Fintype ι] (q : ι → K) (i : ι) :
    Ideal.Quotient.mk (laurentCriticalIdeal q)
      ((laurentCoordinate (K := K) i).val * laurentPartial i (laurentPotential q)) = 0 := by
  rw [logarithmicDerivative_potential, Ideal.Quotient.eq_zero_iff_mem,
    laurentCriticalIdeal_eq_span_logarithmic]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- The coordinate class is a unit because the Laurent coordinate already is a unit. -/
theorem jacobianCoordinate_isUnit (q : ι → K) (i : ι) :
    IsUnit (jacobianCoordinate q i) := by
  exact (laurentCoordinate (K := K) i).isUnit.map
    (Ideal.Quotient.mk (laurentCriticalIdeal q))

/-- Algebra maps out of the quantum presentation are determined by the point classes. -/
theorem quantumPresentation_algHom_ext {A : Type*} [CommRing A] [Algebra K A]
    {q : ι → K} {f g : SphereQuantumPresentation q →ₐ[K] A}
    (h : ∀ i, f (pointClass q i) = g (pointClass q i)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  ext i
  exact h i

/-- Any algebra map with Smith's divisor normalization is the canonical comparison. -/
theorem closedOpen_eq_quantumToJacobian {q : ι → K}
    (CO : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hCO : ∀ i, CO (pointClass q i) = jacobianCoordinate q i) :
    CO = quantumToJacobian q := by
  apply Ideal.Quotient.algHom_ext
  ext i
  exact (hCO i).trans (quantumToJacobian_pointClass q i).symm

/-- Uncompleted length-zero bijectivity follows from the divisor formula and algebra
multiplicativity. Neither bijectivity nor a presentation of the map is a premise. -/
theorem closedOpen_bijective_of_normalization {q : ι → K} (hq : ∀ i, q i ≠ 0)
    (CO : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hCO : ∀ i, CO (pointClass q i) = jacobianCoordinate q i) :
    Function.Bijective CO := by
  rw [closedOpen_eq_quantumToJacobian CO hCO]
  exact quantumToJacobian_bijective hq

/-- The same result for a separately constructed quantum algebra. Its presentation and
the generator formula for the actual closed-open algebra map are explicit inputs. -/
theorem closedOpen_bijective_of_presentation {Q : Type*} [CommRing Q] [Algebra K Q]
    {q : ι → K} (hq : ∀ i, q i ≠ 0) (present : Q ≃ₐ[K] SphereQuantumPresentation q)
    (CO : Q →ₐ[K] LaurentJacobian q)
    (hCO : ∀ i, CO (present.symm (pointClass q i)) = jacobianCoordinate q i) :
    Function.Bijective CO := by
  have h := closedOpen_bijective_of_normalization hq (CO.comp present.symm.toAlgHom) hCO
  constructor
  · intro a b hab
    apply present.injective
    apply h.injective
    change CO (present.symm (present a)) = CO (present.symm (present b))
    simpa only [AlgEquiv.symm_apply_apply] using hab
  · intro y
    obtain ⟨a, ha⟩ := h.surjective y
    exact ⟨present.symm a, ha⟩

end JainFirst.CliffordClosedOpen
