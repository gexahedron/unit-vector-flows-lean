module

public import JainFirst.Pairwise.WindingDeformation

/-! Endpoint reference changes act by Laurent monomials. Their first-order
effect is an endpoint difference times the ordinary coefficient. In particular
the odd coefficient of a vanishing ordinary entry needs no preferred references. -/

@[expose] public noncomputable section

open scoped BigOperators LaurentPolynomial
open TrivSqZeroExt

namespace JainFirst.Pairwise.WindingDeformation

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R]

@[simp] theorem firstJet_T (n : ℤ) :
    firstJet (LaurentPolynomial.T n : R[T;T⁻¹]) = ⟨1, (n : R)⟩ := by
  simpa using (firstJet_monomial (1 : R) n)

/-- The first-order effect of changing the two endpoint references. -/
theorem firstJet_monomial_gauge (A : R[T;T⁻¹]) (a b : ℤ) :
    firstJet (LaurentPolynomial.T a * A * LaurentPolynomial.T (-b)) =
      ⟨(firstJet A).fst, (firstJet A).snd + (a - b : ℤ) * (firstJet A).fst⟩ := by
  rw [map_mul, map_mul, firstJet_T, firstJet_T]
  ext <;> simp
  ring

/-- Once the ordinary entry vanishes, its entire first-order value is
unchanged by any endpoint monomial gauge. -/
theorem firstJet_monomial_gauge_of_fst_zero (A : R[T;T⁻¹]) (a b : ℤ)
    (hA : (firstJet A).fst = 0) :
    firstJet (LaurentPolynomial.T a * A * LaurentPolynomial.T (-b)) =
      firstJet A := by
  rw [firstJet_monomial_gauge, hA]
  ext <;> simp [hA]

/-- Shifting every winding in one fibre by the same endpoint correction
is exactly multiplication by the endpoint Laurent monomials. -/
theorem windingCount_shift {ι : Type*} [Fintype ι]
    (w : ι → R) (n : ι → ℤ) (a b : ℤ) :
    windingCount w (fun i ↦ a + n i - b) =
      LaurentPolynomial.T a * windingCount w n * LaurentPolynomial.T (-b) := by
  simp only [windingCount, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LaurentPolynomial.T_sub, LaurentPolynomial.T_add]
  ring

/-- For a zero ordinary sum the linear term is independent of every
integer shift common to the fibre. -/
theorem firstJet_windingCount_shift_of_sum_zero {ι : Type*} [Fintype ι]
    (w : ι → R) (n : ι → ℤ) (a b : ℤ) (hw : ∑ i, w i = 0) :
    firstJet (windingCount w (fun i ↦ a + n i - b)) =
      firstJet (windingCount w n) := by
  rw [windingCount_shift]
  apply firstJet_monomial_gauge_of_fst_zero
  simpa using hw

/-- Odd-winding cancellation is independent of endpoint references
whenever the original unmarked sum is zero. -/
theorem oddPart_shift_of_sum_zero [CharP R 2] {ι : Type*} [Fintype ι]
    (w : ι → R) (n : ι → ℤ) (a b : ℤ) (hw : ∑ i, w i = 0) :
    ParityMarkedCounts.oddPart w (fun i ↦ decide (((a + n i - b : ℤ) : ZMod 2) = 1)) =
      ParityMarkedCounts.oddPart w (fun i ↦ decide ((n i : ZMod 2) = 1)) := by
  simpa only [firstJet_windingCount_odd] using congrArg
    (fun z : DualNumber R ↦ z.snd) (firstJet_windingCount_shift_of_sum_zero w n a b hw)

variable {X : Type*}

/-- Endpoint monomial change of a matrix of finite strip counts. -/
def referenceGauge (a : X → ℤ) (A : Matrix X X R[T;T⁻¹]) : Matrix X X R[T;T⁻¹] :=
  fun y x ↦ LaurentPolynomial.T (a y) * A y x * LaurentPolynomial.T (-a x)

@[simp] theorem constantMatrix_referenceGauge (a : X → ℤ) (A : Matrix X X R[T;T⁻¹]) :
    constantMatrix (referenceGauge a A) = constantMatrix A := by
  ext y x
  change (firstJet (LaurentPolynomial.T (a y) * A y x * LaurentPolynomial.T (-a x))).fst = _
  rw [firstJet_monomial_gauge]
  rfl

theorem linearMatrix_referenceGauge_apply (a : X → ℤ) (A : Matrix X X R[T;T⁻¹])
    (y x : X) :
    linearMatrix (referenceGauge a A) y x =
      linearMatrix A y x + (a y - a x : ℤ) * constantMatrix A y x := by
  exact congrArg (fun z : DualNumber R ↦ z.snd) (firstJet_monomial_gauge (A y x) (a y) (a x))

/-- The two local odd entries used in the vertex argument can therefore
be computed with separate convenient reference choices. -/
theorem linearMatrix_referenceGauge_of_entry_zero (a : X → ℤ)
    (A : Matrix X X R[T;T⁻¹]) (y x : X) (h : constantMatrix A y x = 0) :
    linearMatrix (referenceGauge a A) y x = linearMatrix A y x := by
  rw [linearMatrix_referenceGauge_apply, h, mul_zero, add_zero]

end JainFirst.Pairwise.WindingDeformation
