module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Slowly varying longitudinal weights for the time-dependent end

An exact transverse coercive L² estimate yields a physical localized
estimate with no trace or defect assumption on the test section.
This is the weighted local ingredient for upgrading the end inverse
to the exponent-four native space.
-/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
local notation "ds" => stdComplexLineReal
local notation "dt" => stdComplexLineImag

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem fixedBoundary_norm_add_sq_le (a b : V) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans add_sq_le

private theorem fixedBoundary_sCutoff_derivatives
    {θ : ℝ → ℝ} {u : Point → V} {z : Point}
    (hθ : DifferentiableAt ℝ θ z.1) (hu : DifferentiableAt ℝ u z) :
    fderiv ℝ (fun z : Point ↦ θ z.1 • u z) z ds =
      θ z.1 • fderiv ℝ u z ds + deriv θ z.1 • u z ∧
    fderiv ℝ (fun z : Point ↦ θ z.1 • u z) z dt = θ z.1 • fderiv ℝ u z dt := by
  have h := (hθ.hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst).smul hu.hasFDerivAt
  have hs := DFunLike.congr_fun h.fderiv ds
  have ht := DFunLike.congr_fun h.fderiv dt
  have he : (θ ∘ (Prod.fst : Point → ℝ)) • u = (fun z : Point ↦ θ z.1 • u z) := by
    funext w
    rfl
  rw [he] at hs ht
  exact ⟨by simpa [stdComplexLineReal_eq] using hs, by simpa [stdComplexLineImag_eq] using ht⟩

omit [NormedSpace ℝ V] in
private theorem fixedBoundary_integrableOn_of_tsupport
    {u : Point → V} (hu : HasCompactSupport u) {f : Point → ℝ} (hf : ContinuousOn f S)
    (h0 : ∀ z, z ∉ tsupport u → f z = 0) : IntegrableOn f S := by
  have hcl : IsClosed S := isClosed_univ.prod isClosed_Icc
  have hK : IsCompact (tsupport u ∩ S) := hu.isCompact.inter_right hcl
  have hI : IntegrableOn f (tsupport u ∩ S) := (hf.mono inter_subset_right).integrableOn_compact hK
  have hI' : IntegrableOn f (tsupport u) (volume.restrict S) := by
    rwa [IntegrableOn, Measure.restrict_restrict hu.isCompact.isClosed.measurableSet]
  exact (integrableOn_iff_integrable_of_support_subset
    (s := tsupport u) (fun z hz ↦ by
      by_contra hn
      exact hz (h0 z hn))).1 hI'

variable [FiniteDimensional ℝ V]

/-- Every slowly varying longitudinal cutoff preserves the genuine
uniform end estimate, with the same cutoff on all physical jets. -/
theorem exists_cobordismFixedBoundary_uniform_timeEnd_localizedL2
    {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (σ : SymplecticForm V) (J : X → ℝ → AlmostComplexStructure V)
    (hJ : ∀ p ∈ K, ∀ t ∈ Width, σ.Compatible (J p t))
    (hJc : ContinuousOn (fun p : X × ℝ ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (K ×ˢ Width))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) :
    ∃ B > (0 : ℝ), ∃ d > (0 : ℝ), ∀ θ : ℝ → ℝ, ContDiff ℝ 2 θ →
      (∀ s, ‖deriv θ s‖ ≤ d * ‖θ s‖) →
      ∀ p ∈ K, ∀ u : Point → V, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ s, u (s, 0) ∈ L₀) → (∀ s, u (s, 1) ∈ L₁) →
      let v (z : Point) := θ z.1 • u z
      let a := B * (∫ z in S, θ z.1 ^ 2 * ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 2)
      (∫ z in S, θ z.1 ^ 2 * (‖u z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy u z)) ≤ a ∧
        (∫ z in S, ‖v z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy v z) ≤ a := by
  obtain ⟨C, hC, hEstimate⟩ := exists_cobordismFixedBoundary_uniform_timeEnd_L2
    hK σ J hJ hJc hL₀ hL₁ hL
  let d := (Real.sqrt (4 * C))⁻¹
  have hRoot : 0 < Real.sqrt (4 * C) := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < d := inv_pos.mpr hRoot
  have hdC : 2 * C * d ^ 2 = 1 / 2 := by
    dsimp [d]
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * C)]
    field_simp
    ring
  refine ⟨(2 + 2 * d ^ 2) * (4 * C), by positivity, d, hd,
    fun θ hθ hRate p hp u hu hcu hBottom hTop ↦ ?_⟩
  let vol : Measure Point := volume.restrict S
  let v (z : Point) := θ z.1 • u z
  let D (w : Point → V) := cobordismFixedBoundary_timeEndCR (J p) w
  let E (w : Point → V) (z : Point) := ‖w z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy w z
  let G (z : Point) := θ z.1 ^ 2 * ‖D u z‖ ^ 2
  let H (z : Point) := θ z.1 ^ 2 * E u z
  have hCut : ContDiff ℝ 2 (fun z : Point ↦ θ z.1) := hθ.comp contDiff_fst
  have hv : ContDiff ℝ 2 v := hCut.smul hu
  have hvc : HasCompactSupport v := hcu.smul_left
  have hJE : ContinuousOn (fun z : Point ↦ (J p z.2).toLinearMap.toContinuousLinearMap) S :=
    hJc.comp (continuous_const.prodMk continuous_snd).continuousOn (fun _ hz ↦ ⟨hp, hz.2⟩)
  have hDiff (w : Point → V) (hw : ContDiff ℝ 2 w) (a : Point) :
      Continuous (fun z : Point ↦ fderiv ℝ w z a) :=
    (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hED (w : Point → V) (hw : ContDiff ℝ 2 w) : Continuous (E w) := by
    exact (hw.continuous.norm.pow 2).add
      (((hDiff w hw ds).norm.pow 2).add ((hDiff w hw dt).norm.pow 2))
  have hD (w : Point → V) (hw : ContDiff ℝ 2 w) : ContinuousOn (D w) S :=
    (hDiff w hw ds).continuousOn.add (hJE.clm_apply (hDiff w hw dt).continuousOn)
  have hN (z : Point) (hz : z ∉ tsupport u) :
      u z = 0 ∧ fderiv ℝ u z = 0 ∧ v z = 0 ∧ fderiv ℝ v z = 0 := by
    have hvc' : z ∉ tsupport v := fun hvz ↦ hz (tsupport_smul_subset_right _ _ hvz)
    exact ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz,
      image_eq_zero_of_notMem_tsupport hvc', fderiv_of_notMem_tsupport ℝ hvc'⟩
  have hI : Integrable (E v) vol := fixedBoundary_integrableOn_of_tsupport hcu (hED v hv).continuousOn
    (fun z hz ↦ by rcases hN z hz with ⟨_, _, hvz, hDv⟩
                   simp [E, cobordismFixedBoundary_timeEndDerivativeEnergy, hvz, hDv])
  have hG : Integrable G vol := fixedBoundary_integrableOn_of_tsupport hcu
    ((hCut.continuous.pow 2).continuousOn.mul ((hD u hu).norm.pow 2))
    (fun z hz ↦ by have hu' := (hN z hz).2.1
                   simp [G, D, cobordismFixedBoundary_timeEndCR, hu'])
  have hH : Integrable H vol := fixedBoundary_integrableOn_of_tsupport hcu
    ((hCut.continuous.pow 2).continuousOn.mul (hED u hu).continuousOn)
    (fun z hz ↦ by rcases hN z hz with ⟨huz, hDu, _, _⟩
                   simp [H, E, cobordismFixedBoundary_timeEndDerivativeEnergy, huz, hDu])
  have hV : Integrable (fun z ↦ ‖D v z‖ ^ 2) vol := fixedBoundary_integrableOn_of_tsupport hcu
    ((hD v hv).norm.pow 2) (fun z hz ↦ by
      have hDv := (hN z hz).2.2.2
      simp [D, cobordismFixedBoundary_timeEndCR, hDv])
  have hCutEq (z : Point) := fixedBoundary_sCutoff_derivatives
    (hθ.differentiable (by norm_num) z.1) (hu.differentiable (by norm_num) z)
  have hWeight (z : Point) : ‖deriv θ z.1 • u z‖ ^ 2 ≤ d ^ 2 * ‖v z‖ ^ 2 := by
    have hle : ‖deriv θ z.1 • u z‖ ≤ d * ‖v z‖ := by
      rw [show v z = θ z.1 • u z from rfl, norm_smul, norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hRate z.1) (norm_nonneg _)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hPointD (z : Point) : ‖D v z‖ ^ 2 ≤ 2 * (G z + d ^ 2 * E v z) := by
    have he : D v z = θ z.1 • D u z + deriv θ z.1 • u z := by
      change fderiv ℝ v z ds + J p z.2 (fderiv ℝ v z dt) =
        θ z.1 • (fderiv ℝ u z ds + J p z.2 (fderiv ℝ u z dt)) + deriv θ z.1 • u z
      rw [(hCutEq z).1, (hCutEq z).2, map_smul, smul_add]
      abel
    rw [he]
    have hA := fixedBoundary_norm_add_sq_le (θ z.1 • D u z) (deriv θ z.1 • u z)
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hA
    have hZ := hWeight z
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hZ
    dsimp only [G, E, cobordismFixedBoundary_timeEndDerivativeEnergy]
    nlinarith only [hA, hZ,
      mul_nonneg (sq_nonneg d) (sq_nonneg ‖fderiv ℝ v z ds‖),
      mul_nonneg (sq_nonneg d) (sq_nonneg ‖fderiv ℝ v z dt‖)]
  have hPointE (z : Point) : H z ≤ (2 + 2 * d ^ 2) * E v z := by
    have he : θ z.1 • fderiv ℝ u z ds = fderiv ℝ v z ds + -(deriv θ z.1 • u z) := by
      rw [(hCutEq z).1]
      abel
    have hDs := fixedBoundary_norm_add_sq_le (fderiv ℝ v z ds) (-(deriv θ z.1 • u z))
    rw [← he, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hDs
    have hDt : ‖fderiv ℝ v z dt‖ ^ 2 = θ z.1 ^ 2 * ‖fderiv ℝ u z dt‖ ^ 2 := by
      rw [(hCutEq z).2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hu₂ : ‖v z‖ ^ 2 = θ z.1 ^ 2 * ‖u z‖ ^ 2 := by
      simp only [v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [H, E, cobordismFixedBoundary_timeEndDerivativeEnergy]
    nlinarith only [hDs, hDt, hu₂, hWeight z, sq_nonneg ‖v z‖,
      sq_nonneg ‖fderiv ℝ v z dt‖,
      mul_nonneg (sq_nonneg d) (sq_nonneg ‖fderiv ℝ v z ds‖),
      mul_nonneg (sq_nonneg d) (sq_nonneg ‖fderiv ℝ v z dt‖)]
  have hi := integral_mono hV ((hG.add (hI.const_mul (d ^ 2))).const_mul 2) hPointD
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hG (hI.const_mul (d ^ 2)), integral_const_mul] at hi
  have h0 := hEstimate p hp v hv hvc (fun s ↦ L₀.smul_mem _ (hBottom s)) (fun s ↦ L₁.smul_mem _ (hTop s))
  have h01 : (∫ z, E v z ∂vol) ≤ C * (∫ z, ‖D v z‖ ^ 2 ∂vol) := h0
  have H := h01.trans (mul_le_mul_of_nonneg_left hi hC.le)
  have H' : (∫ z, E v z ∂vol) ≤ (4 * C) * ∫ z, G z ∂vol := by
    nlinarith only [H, congrArg (fun x : ℝ ↦ x * (∫ z, E v z ∂vol)) hdC]
  refine ⟨(integral_mono hH (hI.const_mul (2 + 2 * d ^ 2)) hPointE).trans ?_, ?_⟩
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left H' (by positivity)
  · apply H'.trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun z ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    nlinarith only [hC, mul_nonneg hC.le (sq_nonneg d)]

end JainFirst.Pairwise
