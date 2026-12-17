/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import all TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
public import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Inner
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The weak Cauchy–Riemann equation with a real boundary test space

The distributional equation is tested against compactly supported fields whose
values on the real axis lie in a fixed subspace. The formal Green boundary term
therefore imposes the linear boundary condition. This file defines the equation
and proves locality, linearity, restriction to the interior, and invariance under
a.e. changes of coefficients and solutions.

Selected from Tau Ceti's rough-coefficient half-plane theory.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set Filter
open scoped InnerProductSpace ContDiff Distributions ENNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω Ω' : Opens ℂ} {Λ : Submodule ℝ V} {q r : ℝ≥0∞}
  {J J' S S' : ℂ → V →L[ℝ] V} {DJ DJ' : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ ξ' η η' : ℂ → V}

/-- `IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η` says that `ξ` is a **weak solution up to the real
axis** of `∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω ∩ {0 ≤ t}`, with `DJ` standing for the weak
derivative of `J` and `Λ` the subspace of admissible boundary values of the test functions: `ξ` is
locally `L^q` and `η` is locally integrable on `Ω ∩ {0 ≤ t}`, and for every test function
`φ ∈ 𝓓(Ω, V)` taking values in `Λ` on `ℝ` the pairing `⟪D* φ, ξ⟫` is integrable on the upper
half-plane with

`∫_{0 < t} ⟪D* φ, ξ⟫ = ∫_{0 < t} ⟪φ, η⟫`,

where `D*` is `TauCeti.crFormalAdjoint J DJ S`. The test functions need not vanish on `ℝ`. Through
the boundary term `∫_ℝ ⟪φ(s), J(s) ξ(s)⟫ ds` of Green's formula this weakly imposes
`⟪Λ, J(s) ξ(s)⟫ = 0` on `ℝ ∩ Ω`, which is the boundary condition `ξ(s) ∈ Λ` when
`J(s)⁻¹ Λᗮ = Λ` (for instance `J(s) = i` and `Λ = ℝⁿ ⊆ ℂⁿ`). As for
`TauCeti.IsWeakCRSolution`, the integrability is part of the definition and the coefficients are
unconstrained. -/
def IsWeakCRSolutionHalf (q : ℝ≥0∞) (Ω : Opens ℂ) (Λ : Submodule ℝ V) (J : ℂ → V →L[ℝ] V)
    (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V) (ξ η : ℂ → V) : Prop :=
  MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ ∧
    LocallyIntegrableOn η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
    ∀ φ : 𝓓(Ω, V), (∀ s : ℝ, (φ : ℂ → V) s ∈ Λ) →
      IntegrableOn (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} ∧
        ∫ z in {z : ℂ | 0 < z.im}, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
          ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, η z⟫_ℝ

/-- The constructor-and-eliminator form of `TauCeti.IsWeakCRSolutionHalf`. -/
theorem isWeakCRSolutionHalf_iff : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η ↔
    MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ ∧
      LocallyIntegrableOn η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      ∀ φ : 𝓓(Ω, V), (∀ s : ℝ, (φ : ℂ → V) s ∈ Λ) →
        IntegrableOn (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} ∧
          ∫ z in {z : ℂ | 0 < z.im}, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
            ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, η z⟫_ℝ :=
  Iff.rfl

namespace IsWeakCRSolutionHalf

/-- A weak solution up to the boundary is locally `L^q` up to the boundary. -/
theorem memLpLoc (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) :
    MemLpLoc q ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ξ := h.1

/-- The right-hand side of a weak equation up to the boundary is locally integrable up to the
boundary. -/
theorem locallyIntegrableOn (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) :
    LocallyIntegrableOn η ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := h.2.1

/-- The pairing of a test function with the right-hand side of a weak equation up to the
boundary is integrable on the upper half-plane. -/
theorem integrableOn_inner (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (φ : 𝓓(Ω, V)) :
    IntegrableOn (fun z => ⟪(φ : ℂ → V) z, η z⟫_ℝ) {z : ℂ | 0 < z.im} :=
  IntegrableOn.mono_set (φ.integrable_inner (h.locallyIntegrableOn.restrict_of_inter Ω.isOpen
    (isClosed_le continuous_const continuous_im))) fun _ hz => le_of_lt hz

/-- The pairing of the formal adjoint of an admissible test function with a weak solution is
integrable on the upper half-plane. -/
theorem integrableOn_inner_crFormalAdjoint (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (φ : 𝓓(Ω, V)) (hφ : ∀ s : ℝ, (φ : ℂ → V) s ∈ Λ) :
    IntegrableOn (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) {z : ℂ | 0 < z.im} :=
  (h.2.2 φ hφ).1

/-- The integral identity defining a weak solution up to the boundary. -/
theorem setIntegral_inner_crFormalAdjoint (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (φ : 𝓓(Ω, V)) (hφ : ∀ s : ℝ, (φ : ℂ → V) s ∈ Λ) :
    ∫ z in {z : ℂ | 0 < z.im}, ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ =
      ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, η z⟫_ℝ :=
  (h.2.2 φ hφ).2

/-- A weak solution on `Ω` is a weak solution on every open set `Ω'` whose part in the closed
upper half-plane lies in that of `Ω`, with the same boundary condition: a test function on `Ω'`
agrees near `{0 ≤ t}` with its product by a cutoff, which is a test function on `Ω`. -/
theorem mono (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (hΩ : (Ω' : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    IsWeakCRSolutionHalf q Ω' Λ J DJ S ξ η := by
  refine ⟨h.memLpLoc.mono_set hΩ, h.locallyIntegrableOn.mono_set hΩ, fun φ hφ => ?_⟩
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  obtain ⟨ψ, hψ, -, hψ1, hψc, hψΩ⟩ := (φ.hasCompactSupport.isCompact.inter_right
    (isClosed_le continuous_const continuous_im)).exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen
    fun z hz => (hΩ ⟨φ.tsupport_subset hz.1, hz.2⟩).1
  let φ' : 𝓓(Ω, V) := ⟨fun z => ψ z • (φ : ℂ → V) z, hψ.smul φ.contDiff,
    hψc.smul_right, (tsupport_smul_subset_left _ _).trans hψΩ⟩
  have hφ' {z : ℂ} (hz : 0 < z.im) : (φ' : ℂ → V) =ᶠ[𝓝 z] φ := by
    by_cases hzφ : z ∈ tsupport (φ : ℂ → V)
    · filter_upwards [hψ1 z ⟨hzφ, hz.le⟩] with w hw
      simp [φ', hw]
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzφ] with w hw
      simp [φ', hw]
  have hadj {z : ℂ} (hz : z ∈ {z : ℂ | 0 < z.im}) :
      ⟪crFormalAdjoint J DJ S φ' z, ξ z⟫_ℝ = ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ := by
    simp only [crFormalAdjoint, (hφ' hz).fderiv_eq, (hφ' hz).eq_of_nhds]
  have hrhs {z : ℂ} (hz : z ∈ {z : ℂ | 0 < z.im}) :
      ⟪(φ' : ℂ → V) z, η z⟫_ℝ = ⟪(φ : ℂ → V) z, η z⟫_ℝ := by
    rw [(hφ' hz).eq_of_nhds]
  obtain ⟨hint, heq⟩ := h.2.2 φ' fun s => Λ.smul_mem (ψ s) (hφ s)
  exact ⟨hint.congr_fun (fun z hz => hadj hz) hH, by
    rwa [setIntegral_congr_fun hH fun z hz => hadj hz,
      setIntegral_congr_fun hH fun z hz => hrhs hz] at heq⟩

/-- A weak solution for the exponent `q` is a weak solution for every smaller exponent. -/
theorem mono_exponent (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (hrq : r ≤ q) :
    IsWeakCRSolutionHalf r Ω Λ J DJ S ξ η :=
  ⟨h.memLpLoc.mono_exponent hrq, h.locallyIntegrableOn, h.2.2⟩

/-- The weak equation up to the boundary is homogeneous in `(ξ, η)`. -/
theorem const_smul (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) (c : ℝ) :
    IsWeakCRSolutionHalf q Ω Λ J DJ S (c • ξ) (c • η) := by
  refine ⟨h.memLpLoc.const_smul c, h.locallyIntegrableOn.smul c, fun φ hφ => ⟨?_, ?_⟩⟩
  · simpa only [IntegrableOn, Pi.smul_apply, inner_smul_right] using
      (h.integrableOn_inner_crFormalAdjoint φ hφ).const_mul c
  · simp only [Pi.smul_apply, inner_smul_right, integral_const_mul,
      h.setIntegral_inner_crFormalAdjoint φ hφ]

/-- The weak equation up to the boundary is compatible with negation of `(ξ, η)`. -/
theorem neg (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) :
    IsWeakCRSolutionHalf q Ω Λ J DJ S (-ξ) (-η) := by
  simpa using h.const_smul (-1)

/-- The weak equation up to the boundary is additive in `(ξ, η)`. -/
theorem add (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (h' : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ' η') :
    IsWeakCRSolutionHalf q Ω Λ J DJ S (ξ + ξ') (η + η') := by
  refine ⟨h.memLpLoc.add h'.memLpLoc, h.locallyIntegrableOn.add h'.locallyIntegrableOn,
    fun φ hφ => ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, inner_add_right]
    exact (h.integrableOn_inner_crFormalAdjoint φ hφ).add
      (h'.integrableOn_inner_crFormalAdjoint φ hφ)
  · simp only [Pi.add_apply, inner_add_right]
    rw [integral_add (h.integrableOn_inner_crFormalAdjoint φ hφ)
        (h'.integrableOn_inner_crFormalAdjoint φ hφ),
      integral_add (h.integrableOn_inner φ) (h'.integrableOn_inner φ),
      h.setIntegral_inner_crFormalAdjoint φ hφ, h'.setIntegral_inner_crFormalAdjoint φ hφ]

/-- The weak equation up to the boundary is compatible with subtraction of `(ξ, η)`. -/
theorem sub (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η)
    (h' : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ' η') :
    IsWeakCRSolutionHalf q Ω Λ J DJ S (ξ - ξ') (η - η') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- **Restriction to the interior.** A weak solution up to the boundary is a weak solution of the
interior equation `TauCeti.IsWeakCRSolution` on the open upper part `Ω ∩ {0 < t}`: a test
function supported there vanishes on `ℝ`, so it is admissible for every boundary condition. -/
theorem isWeakCRSolution (h : IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η) :
    IsWeakCRSolution q Ω.upperHalf J DJ S ξ η := by
  have hsub : (Ω.upperHalf : Set ℂ) ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
    fun z hz => ⟨(Opens.mem_upperHalf.1 hz).1, (Opens.mem_upperHalf.1 hz).2.le⟩
  refine isWeakCRSolution_iff.2
    ⟨h.memLpLoc.mono_set hsub, h.locallyIntegrableOn.mono_set hsub, fun φ => ?_⟩
  have hout {z : ℂ} (hz : z ∉ {z : ℂ | 0 < z.im}) : z ∉ tsupport (φ : ℂ → V) :=
    fun h' => hz (Opens.mem_upperHalf.1 (φ.tsupport_subset h')).2
  have hφΛ (s : ℝ) : (φ : ℂ → V) s ∈ Λ := by
    rw [image_eq_zero_of_notMem_tsupport (hout (by simp))]
    exact Λ.zero_mem
  let ψ : 𝓓(Ω, V) := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans (hsub.trans inter_subset_left)⟩
  have hψ : (ψ : ℂ → V) = φ := rfl
  obtain ⟨hint, heq⟩ := h.2.2 ψ hφΛ
  rw [hψ] at hint heq
  have hzero {f : ℂ → ℝ} (hf : ∀ z, z ∉ tsupport (φ : ℂ → V) → f z = 0) :
      ∀ z, z ∉ {z : ℂ | 0 < z.im} → f z = 0 := fun z hz => hf z (hout hz)
  have hl := hzero (f := fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ)
    fun z hz => by simp [crFormalAdjoint_of_notMem_tsupport hz]
  have hr := hzero (f := fun z => ⟪(φ : ℂ → V) z, η z⟫_ℝ)
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 hint, ?_⟩
  · by_contra hz'
    exact hz (hl z hz')
  · rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
      setIntegral_eq_integral_of_forall_compl_eq_zero hr] at heq

end IsWeakCRSolutionHalf

/-- `ξ = 0` is a weak solution of the homogeneous equation for every boundary condition. -/
@[simp]
theorem isWeakCRSolutionHalf_zero : IsWeakCRSolutionHalf q Ω Λ J DJ S 0 0 :=
  ⟨memLpLoc_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩

/-- Replacing the coefficients, the solution or the right-hand side by functions agreeing with
them almost everywhere on `Ω ∩ {0 ≤ t}` does not change the weak equation up to the boundary. -/
theorem isWeakCRSolutionHalf_congr_ae
    (hJ : J =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] J')
    (hDJ : DJ =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] DJ')
    (hS : S =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] S')
    (hξ : ξ =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] ξ')
    (hη : η =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] η') :
    IsWeakCRSolutionHalf q Ω Λ J DJ S ξ η ↔ IsWeakCRSolutionHalf q Ω Λ J' DJ' S' ξ' η' := by
  have hH : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const measurable_im
  have hrhs (φ : 𝓓(Ω, V)) : ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, η z⟫_ℝ =
      ∫ z in {z : ℂ | 0 < z.im}, ⟪(φ : ℂ → V) z, η' z⟫_ℝ := by
    refine setIntegral_congr_ae hH ?_
    filter_upwards [ae_imp_of_ae_restrict hη] with z hz hz0
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz ⟨hzΩ, le_of_lt hz0⟩]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hzΩ (φ.tsupport_subset h')]
  have hlhs (φ : 𝓓(Ω, V)) : (fun z => ⟪crFormalAdjoint J DJ S φ z, ξ z⟫_ℝ) =ᵐ[volume.restrict
      {z : ℂ | 0 < z.im}] fun z => ⟪crFormalAdjoint J' DJ' S' φ z, ξ' z⟫_ℝ := by
    refine (ae_restrict_iff' hH).2 ?_
    filter_upwards [ae_imp_of_ae_restrict hJ, ae_imp_of_ae_restrict hDJ,
      ae_imp_of_ae_restrict hS, ae_imp_of_ae_restrict hξ] with z hJz hDJz hSz hξz hz0
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · have hz : z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} := ⟨hzΩ, le_of_lt hz0⟩
      simp only [crFormalAdjoint, hJz hz, hDJz hz, hSz hz, hξz hz]
    · have hz : z ∉ tsupport (φ : ℂ → V) := fun h' => hzΩ (φ.tsupport_subset h')
      simp [crFormalAdjoint_of_notMem_tsupport hz]
  simp only [isWeakCRSolutionHalf_iff, hrhs, integral_congr_ae (hlhs _),
    IntegrableOn, integrable_congr (hlhs _)]
  exact and_congr ⟨fun h => h.congr_ae hξ, fun h => h.congr_ae hξ.symm⟩
    (and_congr ⟨fun h => h.congr hη, fun h => h.congr hη.symm⟩ Iff.rfl)


end TauCeti
