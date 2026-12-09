module

public import JainFirst.CliffordQuantumJacobian
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.Floer.CliffordTorus

/-!
# FC-1, algebraic half: translated point classes square to zero in characteristic two

In `SphereQuantumPresentation q = K[xᵢ] / (xᵢ² − qᵢ)` over a field of characteristic two,
with `rᵢ² = qᵢ`, each `xᵢ + rᵢ` squares to zero. Hence `∏ᵢ (xᵢ + rᵢ)`, the expected open–closed
image of the torus point class (product-disc computation, FC-1 in gate8 STATE.md), is
nilpotent and cannot hit the quantum unit. The geometric identification of that open–closed
count is not proved here.
-/

public noncomputable section

open MvPolynomial

namespace JainFirst.Unconditional.Marked

set_option autoImplicit false

variable {K ι : Type} [Field K] [CharP K 2]

/-- Each translated point class squares to zero. -/
theorem translatedPointClass_sq (q r : ι → K) (hr : ∀ i, r i ^ 2 = q i) (i : ι) :
    (CliffordClosedOpen.pointClass q i +
        algebraMap K (Floer.SphereQuantumPresentation q) (r i)) ^ 2 = 0 := by
  have h2 : (2 : Floer.SphereQuantumPresentation q) = 0 := by
    rw [← map_ofNat (algebraMap K (Floer.SphereQuantumPresentation q)) 2,
      CharTwo.two_eq_zero, map_zero]
  have hx : CliffordClosedOpen.pointClass q i ^ 2 =
      algebraMap K (Floer.SphereQuantumPresentation q) (q i) := by
    rw [CliffordClosedOpen.pointClass, ← map_pow, ← Ideal.Quotient.mk_algebraMap,
      Ideal.Quotient.eq, MvPolynomial.algebraMap_eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hq : algebraMap K (Floer.SphereQuantumPresentation q) (r i) ^ 2 =
      algebraMap K (Floer.SphereQuantumPresentation q) (q i) := by
    rw [← map_pow, hr i]
  rw [add_sq, hx, hq, mul_assoc, h2, zero_mul, add_zero, ← two_mul, h2, zero_mul]

/-- The product of all translated point classes is nilpotent (at least one factor). -/
theorem translatedPointClass_prod_isNilpotent [Fintype ι] [Nonempty ι] (q r : ι → K)
    (hr : ∀ i, r i ^ 2 = q i) :
    IsNilpotent (∏ i, (CliffordClosedOpen.pointClass q i +
      algebraMap K (Floer.SphereQuantumPresentation q) (r i))) := by
  refine ⟨2, ?_⟩
  rw [← Finset.prod_pow]
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact Finset.prod_eq_zero (Finset.mem_univ i) (translatedPointClass_sq q r hr i)

end JainFirst.Unconditional.Marked
