module

public import JainFirst.EquatorCompletion
public import JainFirst.MatrixDerivativeHomotopy
public import Mathlib.RingTheory.MvPolynomial.Ideal
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorJacobian

/-! # Successive regular coordinate quotients of the equator Laurent ring -/

public noncomputable section
namespace JainFirst.EquatorJacobian
open MvPolynomial
open scoped Classical

variable {k ι : Type} [Field k] (roots : ι → kˣ)
local notation "P" => MvPolynomial ι k
local notation "S" => Laurent ι k

/-- The constant inclusion splits by Laurent evaluation at all ones. -/
instance laurentCharTwo [CharP k 2] : CharP S 2 :=
  charP_laurent (fun _ : ι => (1 : kˣ))

private abbrev translatedIdeal (s : Set ι) : Ideal P :=
  (Ideal.span (X '' s : Set P)).map (polynomialTranslation roots)

private theorem translated_prime (s : Set ι) : (translatedIdeal roots s).IsPrime := by
  let := span_X_image_isPrime (R := k) s
  exact Ideal.map_isPrime_of_equiv (polynomialTranslation roots)

private theorem translated_disjoint (s : Set ι) :
    Disjoint (variableDenominators ι k : Set P) (translatedIdeal roots s) := by
  have hle : translatedIdeal roots s ≤ polynomialPointIdeal roots :=
    Ideal.map_mono (Ideal.span_mono (Set.image_subset_range _ _))
  apply Set.disjoint_left.mpr
  intro f hf hs
  have h := hle hs
  rw [polynomialPointIdeal_eq_ker, RingHom.mem_ker] at h
  have hu := evaluation_units roots ⟨f, hf⟩
  exact hu.ne_zero h

/-- Setting the translated coordinates in s equal to zero. -/
def parameterIdeal (s : Set ι) : Ideal S := Ideal.span (criticalParameter roots '' s)

private theorem parameterIdeal_eq_map (s : Set ι) :
    parameterIdeal roots s = (translatedIdeal roots s).map (algebraMap P S) := by
  change _ = ((Ideal.span (X '' s : Set P)).map (polynomialTranslation roots : P →+* P)).map _
  rw [parameterIdeal, Ideal.map_map, Ideal.map_span, Set.image_image]
  apply congrArg Ideal.span
  exact Set.image_congr fun i _ => (polynomialTranslation_algebraMap_X roots i).symm

theorem parameterIdeal_prime (s : Set ι) : (parameterIdeal roots s).IsPrime := by
  rw [parameterIdeal_eq_map]
  exact IsLocalization.isPrime_of_isPrime_disjoint (variableDenominators ι k) S _
    (translated_prime roots s) (translated_disjoint roots s)

instance parameterQuotientCharTwo [CharP k 2] (s : Set ι) : CharP (S ⧸ parameterIdeal roots s) 2 := by
  let := parameterIdeal_prime roots s
  exact charP_of_injective_algebraMap (algebraMap k (S ⧸ parameterIdeal roots s)).injective 2

theorem criticalParameter_notMem {s : Set ι} {i : ι} (hi : i ∉ s) :
    criticalParameter roots i ∉ parameterIdeal roots s := by
  intro h
  rw [parameterIdeal_eq_map, ← polynomialTranslation_algebraMap_X roots i] at h
  have h' : polynomialTranslation roots (X i) ∈ ((translatedIdeal roots s).map
      (algebraMap P S)).comap (algebraMap P S) := h
  change polynomialTranslation roots (X i) ∈ ((translatedIdeal roots s).map (algebraMap P S)).under P at h'
  rw [IsLocalization.under_map_of_isPrime_disjoint (variableDenominators ι k) S
    (translated_prime roots s) (translated_disjoint roots s)] at h'
  change polynomialTranslation roots (X i) ∈ (Ideal.span (X '' s : Set P)).map
    ((polynomialTranslation roots).toRingEquiv : P →+* P) at h'
  rw [Ideal.map_comap_of_equiv] at h'
  have hx : X i ∈ Ideal.span (X '' s : Set P) := by simpa [Ideal.mem_comap] using h'
  rw [span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at hx
  simp [hi] at hx

theorem quotientParameter_regular {s : Set ι} {i : ι} (hi : i ∉ s) :
    Function.Injective (fun x : S ⧸ parameterIdeal roots s =>
      Ideal.Quotient.mk _ (criticalParameter roots i) * x) := by
  let := parameterIdeal_prime roots s
  apply mul_right_injective₀
  exact fun h => criticalParameter_notMem roots hi (Ideal.Quotient.eq_zero_iff_mem.mp h)

theorem parameterIdeal_univ : parameterIdeal roots Set.univ = criticalPointIdeal roots := by
  simp [parameterIdeal, criticalPointIdeal, Set.image_univ]

/-- At the last step the residue ring is the actual ground field. -/
def residueEquiv : (S ⧸ parameterIdeal roots Set.univ) ≃+* k :=
  (Ideal.quotEquivOfEq (parameterIdeal_univ roots |>.trans (criticalPointIdeal_eq_ker roots))).trans
    (RingHom.quotientKerEquivOfSurjective (evaluation_surjective roots))

theorem square_mul_partial [Fintype ι] [CharP k 2] {q : ι → k}
    (hroot : ∀ i, (roots i : k) ^ 2 = q i) (i : ι) :
    (laurentCoordinate (K := k) i : S) ^ 2 * laurentPartial i (laurentPotential q) =
      criticalParameter roots i ^ 2 := by
  rw [pow_two, mul_assoc, logarithmicDerivative_potential, mul_logarithmicEquation,
    criticalParameter_sq roots hroot, map_sub, map_pow, ← coe_laurentCoordinate,
    ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]

end JainFirst.EquatorJacobian
