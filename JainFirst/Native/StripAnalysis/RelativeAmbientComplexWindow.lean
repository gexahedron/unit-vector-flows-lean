module

public import JainFirst.Floer.V4.PairExistence.SpatialRelativeWindow
public import JainFirst.Native.StripAnalysis.WeightedComplexTests
public import JainFirst.Native.WeightedAmbientHilbertAction
public import JainFirst.Native.StripAmbientUniversalDetection
import all JainFirst.Floer.Strip
import all JainFirst.StripComplexRealization
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Floer.V4.PairExistence.SpatialRelativeWindow
import Mathlib.Topology.Order.ProjIcc

/-! Compact-window extension on the exact weighted complex strip. -/

public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.UREG
open JainFirst.Native.Slice.Block.F3 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "μ" => (Measure.restrict (volume : Measure Point) openStrip)
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A coefficient known on the closed strip has a bounded continuous
extension from any fixed closed longitudinal window. -/
theorem exists_boundedContinuous_complexWindow {V : Type} [NormedAddCommGroup V]
    {R : Point → V} (hR : ContinuousOn R closedStrip) {L : ℝ} (hL : 0 ≤ L) :
    ∃ R' : ℂ →ᵇ V, ∀ z ∈ Ω, |z.re| ≤ L → R' z = R (z.re, z.im) := by
  let K := Icc (-L) L ×ˢ Icc (0 : ℝ) 1
  have hLL : -L ≤ L := by linarith
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hKDom : K ⊆ closedStrip := fun _ hz ↦ hz.2
  let Rk : C(K, V) := ⟨fun z ↦ R z, continuousOn_iff_continuous_domRestrict.1 (hR.mono hKDom)⟩
  let clamped : C(ℂ, K) := ⟨fun z ↦
    ⟨((projIcc (-L) L hLL z.re : ℝ),
        (projIcc 0 1 zero_le_one z.im : ℝ)),
      (projIcc (-L) L hLL z.re).property,
      (projIcc 0 1 zero_le_one z.im).property⟩,
    (((continuous_subtype_val.comp (continuous_projIcc (h := hLL))).comp Complex.continuous_re).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp Complex.continuous_im)).subtype_mk _⟩
  refine ⟨(BoundedContinuousFunction.mkOfCompact Rk).compContinuous clamped, ?_⟩
  intro z hz h
  have hzIm : z.im ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hz
  have hzRe := abs_le.1 h
  change R ((projIcc (-L) L _ z.re : ℝ), (projIcc 0 1 _ z.im : ℝ)) = _
  rw [projIcc_of_mem _ hzRe, projIcc_of_mem _ hzIm]

theorem memLp_complexWindowWeight (δ L : ℝ) :
    MemLp (fun z : ℂ ↦ Real.exp (δ * |z.re|) * relativeWindowCutoff L (z.re, z.im)) 4 ν :=
  (memLp_relativeWindowWeight δ L).comp_measurePreserving stripRealProd_measurePreserving

/-- The complex strip on which the interior tests run is preconnected. -/
theorem isPreconnected_openComplexStrip : IsPreconnected (Ω : Set ℂ) :=
  ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected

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

variable {A V S : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The actual compact-window action of the Hilbert dictionary suffices for
surjectivity of the two partial derivatives together. The cutoff coefficient
is defined only on the closed strip and extended from a bounded window. -/
theorem surjective_stripWeightedUniversal_of_hilbertWindow
    (L : S →L[ℝ] Lp V 4 ν) (B : HilbertParameters →L[ℝ] Lp V 4 ν) (hL : L.IsFredholm)
    (δ : ℝ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : S, L x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (K : Compacts (ℝ × A)) (u : C(ℂ, ℝ × A)) (R : Point → (A →L[ℝ] A) →L[ℝ] V)
    (hR : ContinuousOn R closedStrip) (hTail : ∀ w ∈ openStrip, R₀ ≤ |w.1| → R w = 0)
    (T : HilbertParameters →L[ℝ] HilbertParameters) (hT : Surjective T)
    (hB : ∀ a : HilbertParameters, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      R (z.re, z.im) (smoothAmbientHilbertMap K (T a) (u z)))
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hFree : ∀ z ∈ W, u z ∈ interior (K : Set (ℝ × A)) ∧ |z.re| ≤ R₀ ∧
      Surjective (R (z.re, z.im)))
    (hInj : ∀ z ∈ W, (𝓝 (u z)).comap u ≤ 𝓝 z) : Surjective (L.coprod B) := by
  obtain ⟨R', hRead⟩ := exists_boundedContinuous_complexWindow
    (V := (A →L[ℝ] A) →L[ℝ] V) hR (show 0 ≤ R₀ + 1 by linarith)
  let κ (z : ℂ) := Real.exp (δ * |z.re|)
  let a (z : ℂ) := κ z * relativeWindowCutoff R₀ (z.re, z.im)
  have ha : MemLp a 4 ν := memLp_complexWindowWeight δ R₀
  have hκ : Continuous κ := Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re.abs)
  have hκa : Continuous a := hκ.mul
    (Real.smoothTransition.continuous.comp (continuous_const.sub Complex.continuous_re.abs))
  let A' := weightedAmbientFieldAction K u R' (ha.toLp a)
  have hA' (F : SmoothFields K) : A' F =ᵐ[ν] fun z ↦ a z • R' z (F (u z)) :=
    (weightedAmbientFieldAction_ae K u R' (ha.toLp a) F).trans
      (ha.coeFn_toLp.mono fun z hz ↦ by
        change (ha.toLp a) z • R' z (F (u z)) = a z • R' z (F (u z))
        rw [hz])
  have hExact : B = A'.comp ((smoothAmbientHilbertMap K).comp T) := by
    ext b : 1
    apply Lp.ext
    filter_upwards [hB b, hA' (smoothAmbientHilbertMap K (T b)),
      ae_restrict_mem openComplexStrip.isOpen.measurableSet] with z h₁ h₂ hz
    change B b z = A' (smoothAmbientHilbertMap K (T b)) z
    rw [h₁, h₂]
    change κ z • R (z.re, z.im) _ = a z • R' z _
    by_cases h : |z.re| ≤ R₀
    · rw [hRead z hz (by linarith), show a z = κ z from by
        unfold a
        rw [relativeWindowCutoff_eq_one h, mul_one]]
    · have h0 := hTail (z.re, z.im) hz (le_of_not_ge h)
      rw [h0, zero_apply, smul_zero]
      by_cases h' : |z.re| ≤ R₀ + 1
      · rw [hRead z hz h', h0, zero_apply, smul_zero]
      · unfold a
        rw [relativeWindowCutoff_eq_zero (le_of_not_ge h'), mul_zero, zero_smul]
  have hFree' (z : ℂ) (hz : z ∈ W) : u z ∈ interior (K : Set (ℝ × A)) ∧ a z ≠ 0 ∧
      Surjective (R' z) := by
    obtain ⟨hK, hh, hOnto⟩ := hFree z hz
    refine ⟨hK, ?_, ?_⟩
    · change κ z * relativeWindowCutoff R₀ (z.re, z.im) ≠ 0
      rw [relativeWindowCutoff_eq_one hh, mul_one]
      exact Real.exp_ne_zero _
    · rw [hRead z (hWΩ hz) (by linarith)]
      exact hOnto
  have hConj : 1 < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  apply surjective_stripWeightedUniversal_of_ambientAction
    (q := ENNReal.ofReal (4 / 3)) L B hL isPreconnected_openComplexStrip hJcr hScr hJsq
    hκ.continuousOn (fun _ _ ↦ Real.exp_ne_zero _) (by norm_num) (by norm_num)
    hConj ENNReal.ofReal_ne_top htest K u u.continuous.continuousOn a hκa.continuousOn
    R' R'.continuous.continuousOn hW hWne hWΩ hFree' hInj
  intro F
  refine ⟨A' F, ?_, hA' F⟩
  rw [hExact]
  exact mem_closure_range_weightedAmbientHilbertAction K u R' (ha.toLp a) T hT F

end JainFirst.Native.StripAnalysis
