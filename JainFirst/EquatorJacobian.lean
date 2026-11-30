module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The equator Jacobian algebra

In characteristic two the relations `zᵢ² - qᵢ` become `εᵢ²` after translating
by square roots of the weights. The resulting quotient has one prime ideal, the
kernel of evaluation at the origin.
-/

public section

noncomputable section

open MvPolynomial

namespace JainFirst.EquatorJacobian

variable {K ι : Type*} [Field K]

/-- The ideal of the quadratic critical equations before inverting the variables. -/
def criticalIdeal (q : ι → K) : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range fun i ↦ X i ^ 2 - C (q i))

/-- The ideal of squares of the translated coordinates. -/
def squareZeroIdeal (ι K : Type*) [Field K] : Ideal (MvPolynomial ι K) :=
  Ideal.span (Set.range fun i ↦ (X i : MvPolynomial ι K) ^ 2)

private def translate (roots : ι → K) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (roots i)) (aeval fun i ↦ X i - C (roots i))
    (by ext i; simp) (by ext i; simp)

private theorem translate_critical (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) (i : ι) :
    translate roots (X i ^ 2 - C (q i)) = (X i : MvPolynomial ι K) ^ 2 := by
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  change aeval (fun i ↦ X i + C (roots i)) (X i ^ 2 - C (q i)) = _
  simp only [map_sub, map_pow, aeval_X, aeval_C, algebraMap_eq]
  rw [← hroot, map_pow]
  calc
    (X i + C (roots i)) ^ 2 - C (roots i) ^ 2 =
        X i ^ 2 + C (2 : K) * X i * C (roots i) := by simp only [map_ofNat]; ring
    _ = X i ^ 2 := by simp [htwo]

/-- Translation by the critical coordinates identifies the quadratic quotient with the
truncated polynomial algebra, sending each `zᵢ` to `εᵢ + λᵢ`. -/
def criticalQuotientEquiv (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) :
    (MvPolynomial ι K ⧸ criticalIdeal q) ≃ₐ[K]
      (MvPolynomial ι K ⧸ squareZeroIdeal ι K) :=
  Ideal.quotientEquivAlg (criticalIdeal q) (squareZeroIdeal ι K) (translate roots) (by
    rw [criticalIdeal, squareZeroIdeal, Ideal.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext (translate_critical roots q hroot)).symm)

theorem criticalQuotientEquiv_mk_X (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) (i : ι) :
    criticalQuotientEquiv roots q hroot (Ideal.Quotient.mk (criticalIdeal q) (X i)) =
      Ideal.Quotient.mk (squareZeroIdeal ι K) (X i + C (roots i)) := by
  rw [criticalQuotientEquiv, Ideal.quotientEquivAlg_mk]
  change Ideal.Quotient.mk (squareZeroIdeal ι K) (aeval (fun i ↦ X i + C (roots i)) (X i)) = _
  rw [aeval_X]

private def augmentation : (MvPolynomial ι K ⧸ squareZeroIdeal ι K) →+* K :=
  Ideal.Quotient.lift (squareZeroIdeal ι K) constantCoeff (by
    apply (Ideal.span_le (I := RingHom.ker constantCoeff)).mpr ?_
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker])

private theorem augmentation_surjective :
    Function.Surjective (augmentation (K := K) (ι := ι)) := by
  intro a
  refine ⟨Ideal.Quotient.mk _ (C a), ?_⟩
  change constantCoeff (C a : MvPolynomial ι K) = a
  simp

private theorem prime_eq_augmentation_ker (P : Ideal (MvPolynomial ι K ⧸ squareZeroIdeal ι K))
    (hP : P.IsPrime) : P = RingHom.ker augmentation := by
  let π := Ideal.Quotient.mk (squareZeroIdeal ι K)
  have hpre : (Ideal.comap π P).IsPrime := hP.comap π
  have hmax : (RingHom.ker (constantCoeff (σ := ι) (R := K))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a ↦ ⟨C a, by simp⟩)
  have hle : RingHom.ker (constantCoeff (σ := ι) (R := K)) ≤ Ideal.comap π P := by
    rw [ker_constantCoeff, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply hpre.mem_of_pow_mem 2
    change π (X i ^ 2) ∈ P
    rw [show π (X i ^ 2) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_range_self i))]
    exact P.zero_mem
  apply Ideal.comap_injective_of_surjective π Ideal.Quotient.mk_surjective
  have hcomp : Ideal.comap π (RingHom.ker augmentation) =
      RingHom.ker (constantCoeff (σ := ι) (R := K)) := by
    ext p
    rfl
  rw [hcomp]
  exact (hmax.eq_of_le hpre.ne_top hle).symm

/-- The truncated polynomial algebra has a unique prime ideal, including for zero variables. -/
theorem squareZeroQuotient_unique_prime :
    ∃! P : Ideal (MvPolynomial ι K ⧸ squareZeroIdeal ι K), P.IsPrime :=
  ⟨RingHom.ker augmentation, RingHom.ker_isPrime augmentation, prime_eq_augmentation_ker⟩

/-- The truncated polynomial algebra is local. -/
theorem squareZeroQuotient_isLocalRing : IsLocalRing (MvPolynomial ι K ⧸ squareZeroIdeal ι K) :=
  IsLocalRing.of_unique_max_ideal ⟨RingHom.ker augmentation,
    RingHom.ker_isMaximal_of_surjective _ augmentation_surjective,
    fun P hP ↦ prime_eq_augmentation_ker P hP.isPrime⟩

/-- The quadratic critical quotient at characteristic two is local when all weights
have square roots in the coefficient field. -/
theorem criticalQuotient_isLocalRing (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) : IsLocalRing (MvPolynomial ι K ⧸ criticalIdeal q) := by
  have := squareZeroQuotient_isLocalRing (K := K) (ι := ι)
  exact (criticalQuotientEquiv roots q hroot).symm.toRingEquiv.isLocalRing

/-- The multiplicative system generated by all the polynomial variables. -/
def variableDenominators (ι K : Type*) [Field K] : Submonoid (MvPolynomial ι K) :=
  Submonoid.closure (Set.range (X : ι → MvPolynomial ι K))

/-- The Laurent polynomial ring obtained by inverting all the variables. -/
abbrev Laurent (ι K : Type*) [Field K] := Localization (variableDenominators ι K)

/-- The extension of the quadratic critical equations to the Laurent polynomial ring. -/
def laurentCriticalIdeal (q : ι → K) : Ideal (Laurent ι K) :=
  (criticalIdeal q).map (algebraMap (MvPolynomial ι K) (Laurent ι K))

/-- An inverted coordinate of the Laurent polynomial ring, bundled as a unit. -/
def laurentCoordinate (i : ι) : (Laurent ι K)ˣ :=
  (IsLocalization.map_units (Laurent ι K) (⟨X i,
    Submonoid.subset_closure (Set.mem_range_self i)⟩ : variableDenominators ι K)).unit

@[simp]
theorem coe_laurentCoordinate (i : ι) :
    (↑(laurentCoordinate (K := K) i) : Laurent ι K) =
      algebraMap (MvPolynomial ι K) (Laurent ι K) (X i) :=
  IsUnit.unit_spec _

/-- The equation `zᵢ - qᵢ zᵢ⁻¹` from the logarithmic derivative of the potential. -/
def logarithmicEquation (q : ι → K) (i : ι) : Laurent ι K :=
  ↑(laurentCoordinate (K := K) i) - algebraMap (MvPolynomial ι K) (Laurent ι K) (C (q i)) *
    ↑((laurentCoordinate (K := K) i)⁻¹ : (Laurent ι K)ˣ)

private theorem mul_logarithmicEquation (q : ι → K) (i : ι) :
    ↑(laurentCoordinate (K := K) i) * logarithmicEquation q i =
      algebraMap (MvPolynomial ι K) (Laurent ι K) (X i ^ 2 - C (q i)) := by
  rw [logarithmicEquation, mul_sub, map_sub, map_pow, pow_two, ← coe_laurentCoordinate]
  let z : (Laurent ι K)ˣ := laurentCoordinate i
  let c := algebraMap (MvPolynomial ι K) (Laurent ι K) (C (q i))
  have h : (z : Laurent ι K) * (c * ↑(z⁻¹)) = c := by
    calc
      (z : Laurent ι K) * (c * ↑(z⁻¹)) = c * (↑(z⁻¹) * (z : Laurent ι K)) := by ac_rfl
      _ = c := by rw [Units.inv_mul, mul_one]
  exact congrArg (fun b : Laurent ι K ↦ (z : Laurent ι K) * (z : Laurent ι K) - b) h

/-- Clearing the invertible variable in each logarithmic equation gives the same ideal. -/
theorem laurentCriticalIdeal_eq_span_logarithmic (q : ι → K) :
    laurentCriticalIdeal q = Ideal.span (Set.range (logarithmicEquation q)) := by
  rw [laurentCriticalIdeal, criticalIdeal, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm <;> apply Ideal.span_le.mpr <;> rintro _ ⟨i, rfl⟩
  · change algebraMap (MvPolynomial ι K) (Laurent ι K) (X i ^ 2 - C (q i)) ∈ _
    rw [← mul_logarithmicEquation]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  · apply (Ideal.unit_mul_mem_iff_mem _ (laurentCoordinate (K := K) i).isUnit).mp
    rw [mul_logarithmicEquation]
    apply Ideal.subset_span
    exact Set.mem_range_self i

private theorem isUnit_mk_X (q : ι → K) (hq : ∀ i, q i ≠ 0) (i : ι) :
    IsUnit (Ideal.Quotient.mk (criticalIdeal q) (X i)) := by
  let π := Ideal.Quotient.mk (criticalIdeal q)
  have hsq : π (X i) ^ 2 = π (C (q i)) := by
    rw [← map_pow, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hu : IsUnit (π (C (q i))) := (isUnit_iff_ne_zero.mpr (hq i)).map (π.comp C)
  have hpow : IsUnit (π (X i) ^ 2) := by rwa [hsq]
  exact isUnit_of_mul_isUnit_left (by simpa only [pow_two] using hpow)

private noncomputable def localizedQuotientEquiv {R : Type*} [CommRing R]
    (M : Submonoid R) (I : Ideal R) (h : ∀ y : M, IsUnit (Ideal.Quotient.mk I y)) :
    (Localization M ⧸ I.map (algebraMap R (Localization M))) ≃+* (R ⧸ I) := by
  let σ := algebraMap R (Localization M)
  let J := I.map σ
  let b : Localization M →+* R ⧸ I := IsLocalization.lift h
  have hb (x : R) : b (σ x) = Ideal.Quotient.mk I x := IsLocalization.lift_eq h x
  let f : Localization M ⧸ J →+* R ⧸ I := Ideal.Quotient.lift J b (by
    change J ≤ RingHom.ker b
    apply (Ideal.map_le_iff_le_comap).mpr
    intro x hx
    change b (σ x) = 0
    exact (hb x).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx))
  let g : R ⧸ I →+* Localization M ⧸ J :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp σ) (by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem σ hx))
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change b (σ a) = Ideal.Quotient.mk I a
    exact hb a
  · apply (RingHom.cancel_right (f := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).mp
    apply IsLocalization.ringHom_ext M
    ext a
    change g (b (σ a)) = Ideal.Quotient.mk J (σ a)
    rw [hb]
    rfl

private theorem localizedQuotientEquiv_mk {R : Type*} [CommRing R]
    (M : Submonoid R) (I : Ideal R) (h : ∀ y : M, IsUnit (Ideal.Quotient.mk I y)) (p : R) :
    localizedQuotientEquiv M I h (Ideal.Quotient.mk _ (algebraMap R (Localization M) p)) =
      Ideal.Quotient.mk I p :=
  IsLocalization.lift_eq h p

/-- The Laurent quadratic quotient is unchanged by inverting the variables, since each
variable already has an invertible square in the quotient. -/
noncomputable def laurentToPolynomialQuotient (q : ι → K) (hq : ∀ i, q i ≠ 0) :
    (Laurent ι K ⧸ laurentCriticalIdeal q) ≃+* (MvPolynomial ι K ⧸ criticalIdeal q) :=
  localizedQuotientEquiv (variableDenominators ι K) (criticalIdeal q) (by
    rintro ⟨p, hp⟩
    induction hp using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact isUnit_mk_X q hq i
    | one => exact isUnit_one
    | mul x y _ _ hx hy => simpa only [map_mul] using hx.mul hy)

/-- In characteristic two the Laurent critical quotient is the algebra of translated
coordinates with square zero. -/
noncomputable def laurentCriticalQuotientEquiv (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) (hq : ∀ i, q i ≠ 0) :
    (Laurent ι K ⧸ laurentCriticalIdeal q) ≃+* (MvPolynomial ι K ⧸ squareZeroIdeal ι K) :=
  (laurentToPolynomialQuotient q hq).trans (criticalQuotientEquiv roots q hroot).toRingEquiv

/-- Under the Laurent quotient equivalence the inverted coordinate `zᵢ` maps to `εᵢ + λᵢ`. -/
theorem laurentCriticalQuotientEquiv_mk_coordinate (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) (hq : ∀ i, q i ≠ 0) (i : ι) :
    laurentCriticalQuotientEquiv roots q hroot hq
      (Ideal.Quotient.mk (laurentCriticalIdeal q) ↑(laurentCoordinate (K := K) i)) =
      Ideal.Quotient.mk (squareZeroIdeal ι K) (X i + C (roots i)) := by
  rw [coe_laurentCoordinate]
  change criticalQuotientEquiv roots q hroot
      (laurentToPolynomialQuotient q hq (Ideal.Quotient.mk _ (algebraMap _ _ (X i)))) = _
  have hπ : laurentToPolynomialQuotient q hq (Ideal.Quotient.mk (laurentCriticalIdeal q)
      (algebraMap (MvPolynomial ι K) (Laurent ι K) (X i))) =
        Ideal.Quotient.mk (criticalIdeal q) (X i) :=
    localizedQuotientEquiv_mk (variableDenominators ι K) (criticalIdeal q) _ (X i)
  rw [hπ, criticalQuotientEquiv_mk_X]

/-- The Laurent critical quotient is local. -/
theorem laurentCriticalQuotient_isLocalRing (roots q : ι → K) [CharP K 2]
    (hroot : ∀ i, roots i ^ 2 = q i) (hq : ∀ i, q i ≠ 0) :
    IsLocalRing (Laurent ι K ⧸ laurentCriticalIdeal q) := by
  have := squareZeroQuotient_isLocalRing (K := K) (ι := ι)
  exact (laurentCriticalQuotientEquiv roots q hroot hq).symm.isLocalRing

end JainFirst.EquatorJacobian
