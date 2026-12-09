module

public import JainFirst.StripLpCokernel

/-!
# Cokernels for the actual raw growing weight

The raw jet norm weights every derivative slot by the same positive function.
Consequently its adjoint equation is imposed on the weighted covector, rather
than on an operator containing a derivative of the absolute-value weight.
This proves interior continuity for arbitrary continuous nonvanishing weights,
including `exp (δ * |s|)`, without an artificial smoothness assertion at `s = 0`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

omit [FiniteDimensional ℝ V] in
/-- A raw weighted state annihilator satisfies the usual weak adjoint equation
after multiplying its covector by the weight. The test lift remains explicit. -/
theorem integral_apply_CR_eq_zero_of_weighted_cokernel
    (A : E →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    {J S : ℂ → V →L[ℝ] V} {κ : ℂ → ℝ}
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : E,
      A x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
        (fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z)))
    (ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ)
    (hℓ : ∀ x, ℓ (A x) = 0) {η : ℂ → V →L[ℝ] ℝ}
    (hrep : ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)),
      ℓ y = ∫ z in Ω, η z (y z)) (φ : 𝓓(Ω, V)) :
    (∫ z, (κ z • η z) (fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z))) = 0 := by
  obtain ⟨x, hx⟩ := htest φ
  have hzero (z : ℂ) (hz : z ∉ Ω) :
      fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z) = 0 := by
    have hzs : z ∉ tsupport (φ : ℂ → V) := fun h ↦ hz (φ.tsupport_subset h)
    simp [fderiv_of_notMem_tsupport ℝ hzs, image_eq_zero_of_notMem_tsupport hzs]
  calc
    _ = ∫ z in Ω, η z (κ z • (fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z))) := by
      simp_rw [smul_apply, map_smul]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [hzero z hz, map_zero, smul_zero]).symm
    _ = ∫ z in Ω, η z (A x z) :=
      integral_congr_ae (hx.mono fun z hz ↦ congrArg (η z) hz.symm)
    _ = ℓ (A x) := (hrep _).symm
    _ = 0 := hℓ x

/-- The actual `Lᵖ` dual of a raw weighted CR realization has a continuous
representative. Only continuity and nonvanishing of the weight are required. -/
theorem exists_continuousOn_weighted_cokernel
    (A : E →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)))
    {J S : ℂ → V →L[ℝ] V} (hJ : ContDiffOn ℝ 2 J Ω) (hS : ContDiffOn ℝ 1 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ∞) (hq : 1 < q) (hqt : q ≠ ∞)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : E,
      A x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
        (fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z)))
    (ℓ : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) →L[ℝ] ℝ)
    (hℓ : ∀ x, ℓ (A x) = 0) :
    ∃ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Ω ∧
      MemLp η q ((volume : Measure ℂ).restrict (Ω : Set ℂ)) ∧
      (∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)),
        ℓ y = ∫ z in Ω, η z (y z)) ∧
      ∀ φ : 𝓓(Ω, V), (∫ z, (κ z • η z) (fderiv ℝ (φ : ℂ → V) z 1 +
        J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z))) = 0 := by
  obtain ⟨η₀, hη₀, hrep⟩ := exists_memLp_dual_representative (q := q) hp hpt ℓ
  have hann := integral_apply_CR_eq_zero_of_weighted_cokernel A htest ℓ hℓ hrep
  obtain ⟨g, hg, hae⟩ := exists_continuousOn_covector_annihilator_of_one_lt
    hJ hS hJ2 hq hqt (hη₀.memLpLoc.continuousOn_smul hκ) hann
  let η : ℂ → V →L[ℝ] ℝ := fun z ↦ (κ z)⁻¹ • g z
  have hη : ContinuousOn η Ω := hκ.inv₀ hκne |>.smul hg
  have hηae : η₀ =ᵐ[volume.restrict Ω] η := by
    filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    change η₀ z = (κ z)⁻¹ • g z
    rw [← hz, smul_smul, inv_mul_cancel₀ (hκne z hzΩ), one_smul]
  have hrep' : ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)),
      ℓ y = ∫ z in Ω, η z (y z) := by
    intro y
    rw [hrep]
    exact integral_congr_ae (hηae.mono fun z hz ↦ congrArg (fun a ↦ a (y z)) hz)
  exact ⟨η, hη, hη₀.ae_eq hηae, hrep',
    integral_apply_CR_eq_zero_of_weighted_cokernel A htest ℓ hℓ hrep'⟩

end JainFirst.Native.Slice.Block.F3
