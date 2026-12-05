module

public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Finite reconstruction from separating scalar observations

A family of continuous linear scalar tests separating a finite-dimensional
submodule contains finitely many tests from which every vector in that
same submodule can be reconstructed continuously and linearly. No
nontriviality of the submodule or nonemptiness of the test family is needed.
-/

public noncomputable section

open Function Metric Set Topology

namespace JainFirst.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Compactness of the unit sphere reduces any separating family to
finitely many observations, with an actual continuous linear left inverse
on the original finite-dimensional submodule. -/
theorem exists_finset_reconstruction_of_separating
    (K : Submodule ℝ X) [FiniteDimensional ℝ K]
    (T : ι → X →L[ℝ] ℝ)
    (hsep : ∀ v : K, v ≠ 0 → ∃ j : ι, T j (v : X) ≠ 0) :
    ∃ F : Finset ι, ∃ R : (F → ℝ) →L[ℝ] K,
      ∀ v : K, R (fun j : F ↦ T j.val (v : X)) = v := by
  classical
  let : ProperSpace K := FiniteDimensional.proper ℝ K
  let U (j : ι) : Set K := {v | T j (v : X) ≠ 0}
  have hU (j : ι) : IsOpen (U j) :=
    isOpen_ne_fun ((T j).continuous.comp K.subtypeL.continuous) continuous_const
  have hcover : sphere (0 : K) 1 ⊆ ⋃ j : ι, U j := by
    intro v hv
    have hv0 : v ≠ 0 := by
      intro hzero
      have hnorm := mem_sphere_zero_iff_norm.mp hv
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    obtain ⟨j, hj⟩ := hsep v hv0
    exact mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨F, hF⟩ := (isCompact_sphere (0 : K) 1).elim_finite_subcover U hU hcover
  let L : K →L[ℝ] (F → ℝ) :=
    ContinuousLinearMap.pi (fun j : F ↦ (T j.val).comp K.subtypeL)
  have hzero : ∀ v : K, L v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    let w : K := ‖v‖⁻¹ • v
    have hw : w ∈ sphere (0 : K) 1 := by
      apply mem_sphere_zero_iff_norm.mpr
      change ‖(‖v‖⁻¹ : ℝ) • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
    obtain ⟨j, hjF, hj⟩ := mem_iUnion₂.mp (hF hw)
    have hvj : T j (v : X) = 0 := by
      have h := congrFun hv (⟨j, hjF⟩ : F)
      exact h
    apply hj
    change T j ((‖v‖⁻¹ : ℝ) • (v : X)) = 0
    rw [map_smul, hvj, smul_zero]
  have hL : Injective L := by
    intro v w hvw
    have hsub : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hzero (v - w) hsub)
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hL
  exact ⟨F, R, fun v ↦ hR v⟩

end JainFirst.Analysis
