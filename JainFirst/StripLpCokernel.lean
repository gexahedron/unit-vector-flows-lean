module

public import JainFirst.StripLpDuality
public import JainFirst.StripCokernelRepresentatives
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous integral representation for actual Lᵖ realizations

A realization of a Cauchy–Riemann operator only has to contain the compactly
supported interior test sections with the correct operator values. Scalar/vector
duality and adjoint interior regularity then prove the continuous-representative
premise of universal transversality. The test-section lift is stated explicitly;
this file makes no assertion about Fredholmness, index, traces, or chord ends.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace TauCeti
open scoped NNReal ENNReal Distributions

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

omit [FiniteDimensional ℝ V] in
/-- An integral representative of a state annihilator annihilates the classical
interior test operator whenever those tests lift to the state realization. -/
theorem integral_apply_CR_eq_zero_of_Lp_cokernel
    (A : E →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) {J S : ℂ → V →L[ℝ] V}
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : E,
      A x =ᵐ[volume.restrict Ω] fun z ↦ fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z))
    (ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ) (hℓ : ∀ x, ℓ (A x) = 0)
    {η : ℂ → V →L[ℝ] ℝ}
    (hrep : ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)), ℓ y = ∫ z in Ω, η z (y z))
    (φ : 𝓓(Ω, V)) :
    (∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z))) = 0 := by
  obtain ⟨x, hx⟩ := htest φ
  have hzero (z : ℂ) (hz : z ∉ Ω) :
      fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z) = 0 := by
    have hzs : z ∉ tsupport (φ : ℂ → V) := fun h ↦ hz (φ.tsupport_subset h)
    simp [fderiv_of_notMem_tsupport ℝ hzs, image_eq_zero_of_notMem_tsupport hzs]
  calc
    (∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z))) =
        ∫ z in Ω, η z (fderiv ℝ (φ : ℂ → V) z 1 +
          J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z)) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [hzero z hz, map_zero]).symm
    _ = ∫ z in Ω, η z (A x z) :=
      integral_congr_ae (hx.mono fun z hz ↦ congrArg (η z) hz.symm)
    _ = ℓ (A x) := (hrep _).symm
    _ = 0 := hℓ x

/-- Continuous integral representatives of state annihilators in an `Lᵖ` realization.
The geometric input is the exact realization of every interior test section.
Boundary and end conditions enter only through that explicit lift hypothesis. -/
theorem exists_continuousOn_Lp_cokernel
    (A : E →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    {J S : ℂ → V →L[ℝ] V} (hJ : ContDiffOn ℝ 2 J Ω) (hS : ContDiffOn ℝ 1 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    (hp : 1 < p) (hpt : p ≠ ∞) (hq : 1 < q) (hqt : q ≠ ∞)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : E,
      A x =ᵐ[volume.restrict Ω] fun z ↦ fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z))
    (ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ) (hℓ : ∀ x, ℓ (A x) = 0) :
    ∃ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Ω ∧ MemLp η q ((volume : Measure ℂ).restrict (Ω : Set ℂ)) ∧
      ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)), ℓ y = ∫ z in Ω, η z (y z) := by
  obtain ⟨η₀, hη₀, hrep⟩ := exists_memLp_dual_representative (q := q) hp hpt ℓ
  have hann := integral_apply_CR_eq_zero_of_Lp_cokernel A htest ℓ hℓ hrep
  obtain ⟨η, hη, hae⟩ := exists_continuousOn_covector_annihilator_of_one_lt
    hJ hS hJ2 hq hqt hη₀.memLpLoc hann
  refine ⟨η, hη, hη₀.ae_eq hae, fun y ↦ ?_⟩
  rw [hrep]
  exact integral_congr_ae (hae.mono fun z hz ↦ congrArg (fun a : V →L[ℝ] ℝ ↦ a (y z)) hz)

end JainFirst.UREG
