module

public import JainFirst.Pairwise.DiscreteLaurentCounts
public import JainFirst.Pairwise.VertexCounts

/-!
# Completed weights as ordinary unit characters

Multiplying every edge weight by the same inverse Laurent variable absorbs
the area exponent into the existing inverse-circulation character. Thus the
field-valued coefficient comparisons apply directly to completed weights.
The support estimates still use the original integer degree; there is only
one Laurent completion.
-/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace JainFirst.Pairwise.DiscreteLaurentCounts

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Exponent and coefficient together define a multiplicative unit character. -/
def monomialUnitHom : Multiplicative ℤ × Rˣ →* (LaurentSeries R)ˣ where
  toFun p := monomialUnit p.1.toAdd p.2
  map_one' := by
    apply Units.ext
    rfl
  map_mul' p q := monomialUnit_add _ _ _ _

theorem monomialUnit_zpow (n z : ℤ) (r : Rˣ) :
    monomialUnit n r ^ z = monomialUnit (z * n) (r ^ z) := by
  simpa [monomialUnitHom, zsmul_eq_mul] using
    (map_zpow (monomialUnitHom (R := R)) (Multiplicative.ofAdd n, r) z).symm

theorem monomialUnit_prod {ι : Type*} (s : Finset ι) (n : ι → ℤ) (r : ι → Rˣ) :
    (∏ i ∈ s, monomialUnit (n i) (r i)) =
      monomialUnit (∑ i ∈ s, n i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    apply Units.ext
    rfl
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    exact (monomialUnit_add _ _ _ _).symm

/-- The edge unit `f T⁻¹` in the same completed coefficient field. -/
def completedEdgeUnit (f : Rˣ) : (LaurentSeries R)ˣ := monomialUnit (-1) f

/-- The unit used by the positive native degree character: `f⁻¹ T`. -/
def completedRootUnit (f : Rˣ) : (LaurentSeries R)ˣ := monomialUnit 1 f⁻¹

@[simp] theorem completedEdgeUnit_inv (f : Rˣ) :
    (completedEdgeUnit f)⁻¹ = completedRootUnit f := by
  simpa only [completedEdgeUnit, completedRootUnit, zpow_neg_one, neg_mul, one_mul, neg_neg] using
    monomialUnit_zpow (-1) (-1) f

theorem completedEdgeUnit_character {ι : Type} [Fintype ι]
    (f : ι → Rˣ) (ν : ι → ℤ) :
    (∏ i, completedEdgeUnit (f i) ^ ν i) =
      monomialUnit (-∑ i, ν i) (∏ i, f i ^ ν i) := by
  simp_rw [completedEdgeUnit, monomialUnit_zpow, mul_neg_one]
  rw [monomialUnit_prod, Finset.sum_neg_distrib]

theorem completedRootUnit_character {ι : Type} [Fintype ι]
    (f : ι → Rˣ) (d : ι → ℤ) :
    (∏ i, completedRootUnit (f i) ^ d i) =
      monomialUnit (∑ i, d i) (∏ i, (f i)⁻¹ ^ d i) := by
  simp_rw [completedRootUnit, monomialUnit_zpow, mul_one]
  exact monomialUnit_prod _ _ _

/-- A coefficient homomorphism acts on the whole completed unit without
changing its integral exponent. -/
theorem map_monomialUnit (f : R →+* S) (n : ℤ) (r : Rˣ) :
    Units.map (coefficientMap f).toMonoidHom (monomialUnit n r) =
      monomialUnit n (Units.map f.toMonoidHom r) := by
  apply Units.ext
  exact coefficientMap_single f n (r : R)

theorem map_completedEdgeUnit (f : R →+* S) (r : Rˣ) :
    Units.map (coefficientMap f).toMonoidHom (completedEdgeUnit r) =
      completedEdgeUnit (Units.map f.toMonoidHom r) :=
  map_monomialUnit f (-1) r

/-- A common Laurent rescaling preserves a finite conservation relation. -/
theorem completedEdgeUnit_sum_zero {ι : Type*} [Fintype ι]
    (f : ι → Rˣ) (hf : ∑ i, (f i : R) = 0) :
    (∑ i, (completedEdgeUnit (f i) : LaurentSeries R)) = 0 := by
  ext n
  by_cases hn : n = -1
  · subst n
    simpa [completedEdgeUnit, HahnSeries.coeff_sum] using hf
  · simp [completedEdgeUnit, HahnSeries.coeff_sum, hn]

variable {K : Type} [Field K]

/-- The actual graph weight at the rescaled edge units is exactly its
completed monomial, for every integer exponent vector. -/
theorem stripWeight_completedEdgeUnit {ι : Type} [Fintype ι]
    (f : ι → Kˣ) (ν : ι → ℤ) :
    stripWeight (fun i ↦ completedEdgeUnit (f i)) ν =
      monomialUnit (-∑ i, ν i) (stripWeight f ν) :=
  completedEdgeUnit_character f ν

end JainFirst.Pairwise.DiscreteLaurentCounts
