module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndConvolution
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSobolev
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndCutoff
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Uniform L⁴ value coercivity at the exact time-dependent end

Longitudinal weighted L² control, the two closed-strip slice inequalities,
and continuous averaging give a genuine L⁴ estimate on the value with
no residual lower-order term. The transverse coefficient is unchanged on
the entire physical strip.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
set_option quotPrecheck false in
local notation "ν" => ((volume : Measure Point).restrict S)
local notation "ds" => stdComplexLineReal
local notation "dt" => stdComplexLineImag

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The nonautonomous homogeneous CR operator uniformly controls the
L⁴ value on its true transverse compact test sections. -/
theorem exists_cobordismFixedBoundary_uniform_timeEnd_valueFour
    {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (σ : SymplecticForm V) (J : X → ℝ → AlmostComplexStructure V)
    (hJ : ∀ p ∈ K, ∀ t ∈ Width, σ.Compatible (J p t))
    (hJc : ContinuousOn (fun p : X × ℝ ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (K ×ˢ Width))
    {L₀ L₁ : Submodule ℝ V} (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hL : Disjoint L₀ L₁) :
    ∃ B > (0 : ℝ), ∀ p ∈ K, ∀ u : Point → V, ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ s, u (s, 0) ∈ L₀) → (∀ s, u (s, 1) ∈ L₁) →
      (∫ z in S, ‖u z‖ ^ 4) ≤ B * (∫ z in S, ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 4) := by
  obtain ⟨C, hC, d, hd, hLoc⟩ := exists_cobordismFixedBoundary_uniform_timeEnd_localizedL2
    hK σ J hJ hJc hL₀ hL₁ hL
  obtain ⟨B, hB, hSob⟩ := exists_cobordismFixedBoundary_timeEnd_sobolevFour (V := V)
  let θ := cobordismFixedBoundary_timeEndWeight d 0
  let k₂ := ∫ s : ℝ, θ s ^ 2
  let k₄ := ∫ s : ℝ, θ s ^ 4
  have hθ : Continuous θ := (contDiff_cobordismFixedBoundary_timeEndWeight d 0).continuous
  have hθ₂ : Integrable (fun s ↦ θ s ^ 2) := integrable_cobordismFixedBoundary_timeEndWeight_pow hd (by norm_num)
  have hθ₄ : Integrable (fun s ↦ θ s ^ 4) := integrable_cobordismFixedBoundary_timeEndWeight_pow hd (by norm_num)
  have hk₂ : 0 < k₂ := integral_cobordismFixedBoundary_timeEndWeight_pow_pos hd (by norm_num)
  have hk₄ : 0 < k₄ := integral_cobordismFixedBoundary_timeEndWeight_pow_pos hd (by norm_num)
  have hθle (s : ℝ) : θ s ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (cobordismFixedBoundary_timeEndWeight_pos d 0 s).le
      (cobordismFixedBoundary_timeEndWeight_le_one hd.le 0 s) 2
  let b₀ := B * C ^ 2
  refine ⟨b₀ * k₂ ^ 2 / k₄, by dsimp only [b₀]; positivity, fun p hp u hu hcu hLw hUp ↦ ?_⟩
  let clip (t : ℝ) : ℝ := max 0 (min 1 t)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclipIn (t : ℝ) : clip t ∈ Width := by
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclipId {t : ℝ} (ht : t ∈ Width) : clip t = t := by
    dsimp [clip]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let D (z : Point) := fderiv ℝ u z ds + (J p (clip z.2)).toLinearMap.toContinuousLinearMap (fderiv ℝ u z dt)
  have hDa (z : Point) (hz : z ∈ S) : D z = cobordismFixedBoundary_timeEndCR (J p) u z := by
    change fderiv ℝ u z ds + J p (clip z.2) (fderiv ℝ u z dt) =
      fderiv ℝ u z ds + J p z.2 (fderiv ℝ u z dt)
    rw [hclipId hz.2]
  have hJ' : Continuous (fun z : Point ↦ (J p (clip z.2)).toLinearMap.toContinuousLinearMap) := by
    rw [← continuousOn_univ]
    exact hJc.comp (continuous_const.prodMk (hclip.comp continuous_snd)).continuousOn
      (fun z _ ↦ ⟨hp, hclipIn z.2⟩)
  have hdU := hu.continuous_fderiv (by norm_num)
  have hD : Continuous D := (hdU.clm_apply continuous_const).add (hJ'.clm_apply (hdU.clm_apply continuous_const))
  have hDc : HasCompactSupport D := by
    apply hcu.isCompact.of_isClosed_subset (isClosed_tsupport D)
    apply closure_minimal _ (isClosed_tsupport u)
    intro z hz
    by_contra hn
    have hdz := fderiv_of_notMem_tsupport ℝ hn
    exact hz (by simp [D, hdz])
  have hUf : Continuous (fun z ↦ ‖u z‖ ^ 4) := hu.continuous.norm.pow 4
  have hDf : Continuous (fun z ↦ ‖D z‖ ^ 4) := hD.norm.pow 4
  have hU₄ : Integrable (fun z ↦ ‖u z‖ ^ 4) ν :=
    (hUf.integrable_of_hasCompactSupport
      (hcu.norm.comp_left (g := fun r : ℝ ↦ r ^ 4) (by norm_num))).integrableOn
  have hD₄' : Integrable (fun z ↦ ‖D z‖ ^ 4) ν :=
    (hDf.integrable_of_hasCompactSupport
      (hDc.norm.comp_left (g := fun r : ℝ ↦ r ^ 4) (by norm_num))).integrableOn
  have hD₄ : Integrable (fun z ↦ (‖D z‖ ^ 2) ^ 2) ν :=
    hD₄'.congr (Filter.Eventually.of_forall (fun _ ↦ by ring))
  have hPoint (c : ℝ) : (∫ z, θ (z.1 - c) ^ 4 * ‖u z‖ ^ 4 ∂ν) ≤
      b₀ * (∫ z, θ (z.1 - c) ^ 2 * ‖D z‖ ^ 2 ∂ν) ^ 2 := by
    let φ := cobordismFixedBoundary_timeEndWeight d c
    let v (z : Point) := φ z.1 • u z
    let e := ∫ z in S, ‖v z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy v z
    have he : 0 ≤ e := integral_nonneg (fun z ↦ by
      dsimp only [cobordismFixedBoundary_timeEndDerivativeEnergy]; positivity)
    have hφ : ContDiff ℝ 2 φ := (contDiff_cobordismFixedBoundary_timeEndWeight d c).of_le (by simp)
    have hφTr (s : ℝ) : φ s = θ (s - c) := by simp [φ, θ, cobordismFixedBoundary_timeEndWeight]
    have hφD (s : ℝ) : ‖deriv φ s‖ ≤ d * ‖φ s‖ := norm_cobordismFixedBoundary_timeEndWeight_deriv_le hd.le c s
    have hv : ContDiff ℝ 2 v := (hφ.comp contDiff_fst).smul hu
    have hcv : HasCompactSupport v := hcu.smul_left
    have hA := (hLoc φ hφ hφD p hp u hu hcu hLw hUp).2
    change e ≤ C * (∫ z in S, φ z.1 ^ 2 * ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 2) at hA
    have hEq : (∫ z in S, φ z.1 ^ 2 * ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 2) =
        ∫ z, θ (z.1 - c) ^ 2 * ‖D z‖ ^ 2 ∂ν :=
      setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
        (fun z hz ↦ by rw [hφTr, hDa z hz])
    rw [hEq] at hA
    have hV := hSob v (hv.of_le (by norm_num)) hcv
    have hVeq : (∫ z in S, ‖v z‖ ^ 4) = ∫ z, θ (z.1 - c) ^ 4 * ‖u z‖ ^ 4 ∂ν := by
      apply integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ ?_))
      change ‖φ z.1 • u z‖ ^ 4 = _
      rw [hφTr, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (cobordismFixedBoundary_timeEndWeight_pos d 0 _)]
    rw [hVeq] at hV
    exact hV.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hA 2) hB.le).trans_eq (by
      dsimp [b₀]; ring))
  have h := cobordismFixedBoundary_timeEnd_globalFour_of_localized
    (a := fun z ↦ ‖u z‖ ^ 4) (b := fun z ↦ ‖D z‖ ^ 2) hθ.measurable hθ₂ hθ₄ hk₄ hθle
    (fun s ↦ (cobordismFixedBoundary_timeEndWeight_pos d 0 s).le)
    (show 0 ≤ b₀ by dsimp [b₀]; positivity) (hu.continuous.norm.pow 4).measurable hU₄
    (fun z ↦ by positivity) (hD.norm.pow 2).measurable hD₄ (fun z ↦ sq_nonneg _) hPoint
  have hEq : (∫ z, (‖D z‖ ^ 2) ^ 2 ∂ν) =
      ∫ z in S, ‖cobordismFixedBoundary_timeEndCR (J p) u z‖ ^ 4 :=
    setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc)
      (fun z hz ↦ by rw [hDa z hz]; ring)
  exact h.trans_eq (by dsimp only [k₂, k₄]; rw [hEq])

end JainFirst.Pairwise
