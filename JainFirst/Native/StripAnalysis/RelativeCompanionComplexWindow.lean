module

public import JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow
public import JainFirst.Native.NativeKleinHilbertWeighted
public import JainFirst.Native.StripCompanionUniversalDetection
import all JainFirst.Native.StripAnalysis.RelativeAmbientComplexWindow

/-! Weighted Hilbert transversality for one correlated finite-companion action. -/

public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.UREG
open JainFirst.Native.Slice.Block.F3 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem four_eq_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num

local instance : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

local instance : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff]
  rw [four_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

variable {A V S ι : Type} [Fintype ι]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The actual common Hilbert dictionary detects every weighted cokernel
through a finite sum of companion evaluations. Only continuity on a fixed
closed strip window is required of the physical fibre actions. -/
theorem surjective_stripWeightedUniversal_of_companionHilbertWindow
    (L : S →L[ℝ] Lp V 4 ν) (B : HilbertParameters →L[ℝ] Lp V 4 ν) (hL : L.IsFredholm)
    (δ : ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : S, L x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (K : Compacts (ℝ × A)) (i₀ : ι) (u : ι → C(ℂ, ℝ × A))
    (R : ι → Point → (A →L[ℝ] A) →L[ℝ] V)
    (hR : ∀ i, ContinuousOn (R i) closedStrip)
    (hTail : ∀ i w, w ∈ openStrip → R₀ ≤ |w.1| → R i w = 0)
    (T : HilbertParameters →L[ℝ] HilbertParameters) (hT : Surjective T)
    (hB : ∀ a : HilbertParameters, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      (∑ i, R i (z.re, z.im) (smoothAmbientHilbertMap K (T a) (u i z))))
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hFree : ∀ z ∈ W, u i₀ z ∈ interior (K : Set (ℝ × A)) ∧ |z.re| ≤ R₀ ∧
      Surjective (R i₀ (z.re, z.im)))
    (hInj : ∀ z ∈ W, (𝓝 (u i₀ z)).comap (u i₀) ≤ 𝓝 z)
    (hSeparate : ∀ z ∈ W, ∃ N ∈ 𝓝 (u i₀ z),
      ∀ i, i ≠ i₀ → ∀ w ∈ Ω, u i w ∉ N) : Surjective (L.coprod B) := by
  classical
  choose R' hRead using fun i ↦ exists_boundedContinuous_complexWindow
    (V := (A →L[ℝ] A) →L[ℝ] V) (hR i) (show 0 ≤ R₀ + 1 by linarith)
  let κ (z : ℂ) := Real.exp (δ * |z.re|)
  let a (z : ℂ) := κ z * relativeWindowCutoff R₀ (z.re, z.im)
  have ha : MemLp a 4 ν := memLp_complexWindowWeight δ R₀
  have hκ : Continuous κ := Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re.abs)
  have hκa : Continuous a := hκ.mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub Complex.continuous_re.abs))
  let A' := weightedCompanionFieldAction K u R' (ha.toLp a)
  have hA' (F : SmoothFields K) : A' F =ᵐ[ν] fun z ↦ a z • ∑ i, R' i z (F (u i z)) :=
    (weightedCompanionFieldAction_ae K u R' (ha.toLp a) F).trans
      (ha.coeFn_toLp.mono fun z hz ↦ by
        change (ha.toLp a) z • (∑ i, R' i z (F (u i z))) = a z • (∑ i, R' i z (F (u i z)))
        rw [hz])
  have hExact : B = A'.comp ((smoothAmbientHilbertMap K).comp T) := by
    ext b : 1
    apply Lp.ext
    filter_upwards [hB b, hA' (smoothAmbientHilbertMap K (T b)),
      ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z h₁ h₂ hz
    change B b z = A' (smoothAmbientHilbertMap K (T b)) z
    rw [h₁, h₂]
    change κ z • (∑ i, R i (z.re, z.im) _) = a z • (∑ i, R' i z _)
    rw [Finset.smul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : |z.re| ≤ R₀
    · rw [hRead i z hz (by linarith), show a z = κ z from by
        unfold a
        rw [relativeWindowCutoff_eq_one h, mul_one]]
    · have h0 := hTail i (z.re, z.im) hz (le_of_not_ge h)
      rw [h0, zero_apply, smul_zero]
      by_cases h' : |z.re| ≤ R₀ + 1
      · rw [hRead i z hz h', h0, zero_apply, smul_zero]
      · unfold a
        rw [relativeWindowCutoff_eq_zero (le_of_not_ge h'), mul_zero, zero_smul]
  have hFree' (z : ℂ) (hz : z ∈ W) : u i₀ z ∈ interior (K : Set (ℝ × A)) ∧ a z ≠ 0 ∧
      Surjective (R' i₀ z) := by
    obtain ⟨hK, hh, hOnto⟩ := hFree z hz
    refine ⟨hK, ?_, ?_⟩
    · change κ z * relativeWindowCutoff R₀ (z.re, z.im) ≠ 0
      rw [relativeWindowCutoff_eq_one hh, mul_one]
      exact Real.exp_ne_zero _
    · rw [hRead i₀ z (hWΩ hz) (by linarith)]
      exact hOnto
  have hConj : 1 < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  apply surjective_stripWeightedUniversal_of_companionAction
    (q := ENNReal.ofReal (4 / 3)) L B hL isPreconnected_openComplexStrip hJcr hScr hJsq
    hκ.continuousOn (fun _ _ ↦ Real.exp_ne_zero _) (by norm_num) (by norm_num)
    hConj ENNReal.ofReal_ne_top htest K i₀ (fun i ↦ u i) (u i₀).continuous.continuousOn a hκa.continuousOn
    (fun i ↦ R' i) (R' i₀).continuous.continuousOn hW hWne hWΩ hFree' hInj hSeparate
  intro F
  refine ⟨A' F, ?_, hA' F⟩
  rw [hExact]
  exact mem_closure_range_weightedCompanionHilbertAction K u R' (ha.toLp a) T hT F

end JainFirst.Native.StripAnalysis
