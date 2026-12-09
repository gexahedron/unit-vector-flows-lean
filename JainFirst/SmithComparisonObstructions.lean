module

public import JainFirst.SmithFilteredComparison
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.LinearAlgebra.TensorProduct.Separation
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Two incorrect weakenings of the Smith comparison

Even over the complete Noetherian local ring `K[[t]]`, injectivity on the cohomology of
every associated graded piece does not imply injectivity on completed cohomology. The map
from `S` in even parity to the parity complex `S --t--> S` is the identity in even parity.
On associated gradeds the differential vanishes, but the class of `t` becomes a boundary.

Also an `S`-linear map from `S tensor[K] Q` to `S/(t^2)` cannot be injective for nonzero `Q`.
Smith and the paper use `QH` as a vector space over `K` in the completed square.
-/

@[expose] public noncomputable section

namespace JainFirst.SmithComparison

open LinearMap
open scoped TensorProduct

variable {A : Type*} [CommRing A]

/-- The parity differential whose odd-to-even map is multiplication by `r`. -/
def torsionDifferential (r : A) : Module.End A (A × A) :=
  (r • LinearMap.snd A A A).prod 0

/-- The differential sends `(a,b)` to `(r*b,0)`. -/
@[simp] theorem torsionDifferential_apply (r : A) (x : A × A) :
    torsionDifferential r x = (r * x.2, 0) := rfl

/-- The displayed parity differential squares to zero. -/
theorem torsionDifferential_square (r : A) :
    torsionDifferential r ∘ₗ torsionDifferential r = 0 := by
  apply LinearMap.ext
  intro x
  simp

/-- The even inclusion is a chain map from the zero-differential module. -/
theorem torsionInclusion_comm (r : A) :
    LinearMap.inl A A A ∘ₗ (0 : Module.End A A) =
      torsionDifferential r ∘ₗ LinearMap.inl A A A := by
  apply LinearMap.ext
  intro x
  simp
  rfl

/-- The product ideal-power filtration on the two parity summands. -/
abbrev torsionFiltration (I : Ideal A) (n : ℕ) : Submodule A (A × A) :=
  (adicFiltration I A n).prod (adicFiltration I A n)

/-- The even inclusion preserves these filtrations. -/
theorem torsionInclusion_filtered (I : Ideal A) (n : ℕ) :
    adicFiltration I A n ≤ (torsionFiltration I n).comap (LinearMap.inl A A A) :=
  fun _ hx ↦ ⟨hx, zero_mem _⟩

/-- The torsion differential preserves the filtration. -/
theorem torsionDifferential_filtered (I : Ideal A) (r : A) (n : ℕ) :
    torsionFiltration I n ≤ (torsionFiltration I n).comap (torsionDifferential r) := by
  intro x hx
  rw [Submodule.mem_comap, torsionDifferential_apply]
  exact ⟨(adicFiltration I A n).smul_mem r hx.2, zero_mem _⟩

private theorem torsionDifferential_raises (I : Ideal A) (r : A) (hr : r ∈ I)
    (n : ℕ) {x : A × A} (hx : x ∈ torsionFiltration I n) :
    torsionDifferential r x ∈ torsionFiltration I (n + 1) := by
  rw [torsionDifferential_apply]
  refine ⟨?_, zero_mem _⟩
  have hx₂ : x.2 ∈ I ^ n := by
    simpa only [adicFiltration, Ideal.smul_eq_mul, Ideal.mul_top, SetLike.mem_coe] using hx.2
  change r * x.2 ∈ (I ^ (n + 1) • ⊤ : Ideal A)
  rw [Ideal.smul_eq_mul, Ideal.mul_top, pow_succ']
  exact Ideal.mul_mem_mul hr hx₂

/-- The actual associated graded cohomology map of the even inclusion. -/
abbrev torsionGradedCohomologyMap (I : Ideal A) (r : A) (n : ℕ) :=
  homologyMap
        (gradedMap (adicFiltration I A) (torsionFiltration I) (LinearMap.inl A A A)
          (torsionInclusion_filtered I) n)
        (gradedMap_square _ 0 (by simp) (preserves_adicFiltration I 0) n)
        (gradedMap_square _ (torsionDifferential r) (torsionDifferential_square r)
          (torsionDifferential_filtered I r) n)
        (gradedMap_comm _ _ 0 (torsionDifferential r) (LinearMap.inl A A A)
          (torsionInclusion_comm r) (preserves_adicFiltration I 0)
          (torsionDifferential_filtered I r) (torsionInclusion_filtered I) n)

/-- Every associated graded cohomology map in this example is injective. -/
theorem torsionInclusion_graded_injective (I : Ideal A) (r : A) (hr : r ∈ I) (n : ℕ) :
    Function.Injective (torsionGradedCohomologyMap I r n) := by
  have hdz : gradedMap (torsionFiltration I) (torsionFiltration I) (torsionDifferential r)
      (torsionDifferential_filtered I r) n = 0 := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, gradedMap_mk, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact torsionDifferential_raises I r hr n x.property
  apply (homologyMap_injective_iff _ _ _ _).mpr
  intro x _ hx
  have hfx : gradedMap (adicFiltration I A) (torsionFiltration I) (LinearMap.inl A A A)
      (torsionInclusion_filtered I) n x = 0 := by
    simpa only [hdz, range_zero, Submodule.mem_bot] using hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [gradedMap_mk, Submodule.Quotient.mk_eq_zero] at hfx
  have hx0 : (Submodule.Quotient.mk x : GradedPiece (adicFiltration I A) n) = 0 :=
    Submodule.Quotient.mk_eq_zero _ |>.mpr hfx.1
  rw [hx0]
  exact zero_mem _

/-- In total cohomology, the nonzero class of `r` is killed by the same inclusion. -/
theorem torsionInclusion_homology_not_injective (r : A) (hr : r ≠ 0) :
    ¬ Function.Injective (homologyMap (LinearMap.inl A A A)
      (show (0 : Module.End A A) ∘ₗ 0 = 0 by simp) (torsionDifferential_square r)
      (torsionInclusion_comm r)) := by
  rw [homologyMap_injective_iff]
  intro h
  have hboundary : r ∈ range (0 : Module.End A A) := h r (by simp) ⟨(0, 1), by simp⟩
  exact hr (by simpa only [range_zero, Submodule.mem_bot] using hboundary)

/-- **A complete characteristic-two-compatible counterexample.** Over `K[[t]]`, both
filtrations are complete and separated and every graded cohomology map is injective,
whereas the completed cohomology map is not injective. This holds over every field. -/
theorem powerSeries_graded_injective_counterexample (K : Type*) [Field K] :
    let I : Ideal (PowerSeries K) := Ideal.span {PowerSeries.X}
    TauCeti.IsCompleteFiltration (adicFiltration I (PowerSeries K)) ∧
      TauCeti.IsCompleteFiltration (torsionFiltration I) ∧
      (∀ n, Function.Injective (torsionGradedCohomologyMap I PowerSeries.X n)) ∧
      ¬ Function.Injective (homologyMap
        (LinearMap.inl (PowerSeries K) (PowerSeries K) (PowerSeries K))
        (show (0 : Module.End (PowerSeries K) (PowerSeries K)) ∘ₗ 0 = 0 by simp)
        (torsionDifferential_square (PowerSeries.X : PowerSeries K))
        (torsionInclusion_comm (PowerSeries.X : PowerSeries K))) := by
  dsimp only
  refine ⟨completeFiltration_adic _, completeFiltration_prod (completeFiltration_adic _)
    (completeFiltration_adic _), fun n ↦ ?_, ?_⟩
  · exact torsionInclusion_graded_injective _ _ (Ideal.subset_span (Set.mem_singleton _)) n
  · exact torsionInclusion_homology_not_injective _ PowerSeries.X_ne_zero

section Tensor

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A coefficient-annihilated target cannot receive an injective map from a scalar
extension that has a nonzero vector surviving that scalar. -/
theorem tensor_to_annihilated_not_injective [Algebra K A]
    {B : Type*} [AddCommGroup B] [Module A B] (r : A) (hr : r ≠ 0)
    (v : V) (hv : v ≠ 0) (hB : ∀ b : B, r • b = 0)
    (f : A ⊗[K] V →ₗ[A] B) : ¬ Function.Injective f := by
  intro hf
  apply TauCeti.tmul_ne_zero (R := K) hr hv
  apply hf
  rw [map_zero, show r ⊗ₜ[K] v = r • (1 ⊗ₜ[K] v) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hB]

/-- In particular `K[[t]] tensor[K] V` cannot inject linearly over `K[[t]]` into the
non-reduced Jacobian `K[[t]]/(t^2)` for nonzero `V`. The obstruction persists in char 2. -/
theorem powerSeriesTensor_to_squareZero_not_injective
    (v : V) (hv : v ≠ 0)
    (f : PowerSeries K ⊗[K] V →ₗ[PowerSeries K]
      PowerSeries K ⧸ Ideal.span {(PowerSeries.X : PowerSeries K) ^ 2}) :
    ¬ Function.Injective f := by
  apply tensor_to_annihilated_not_injective (PowerSeries.X ^ 2 : PowerSeries K)
    (pow_ne_zero _ PowerSeries.X_ne_zero) v hv (f := f)
  intro b
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_eq_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

end Tensor

end JainFirst.SmithComparison
