module

public import JainFirst.Native.StripAnalysis.StripScalarCrossingModes
public import JainFirst.Native.StripAnalysis.StripScalarModeWeak
public import JainFirst.Native.StripAnalysis.StripScalarWeakTrajectory
import all JainFirst.Native.StripAnalysis.StripScalarModeWeak
import all JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
import all JainFirst.Native.StripAnalysis.StripModeSlice
import JainFirst.Native.StripAnalysis.ValueRepresentative
import JainFirst.Floer.V4.PairExistence.StripTubeValueReader

/-! The kernel of the positive scalar crossing consists of the actual zero mode. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Ioo (0 : ℝ) 1
local notation "ν" => (volume.restrict Width : Measure ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : IsProbabilityMeasure ν := ⟨by simp⟩

private theorem exists_scalarStripBoundedRead (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ R : StripW1p δ scalarStripRealPlanes 4 →L[ℝ] (Point →ᵇ ℂ),
      ∀ x, (R x : Point → ℂ) =ᵐ[μStrip] stripSobolevValue δ hδ scalarStripRealPlanes 4 x := by
  obtain ⟨A, hA, _⟩ := exists_growingStrip_vanishingRepresentative δ hδ scalarStripRealPlanes
  let a : StripW1p δ scalarStripRealPlanes 4 →ₗ[ℝ] (ClosedStripDomain →ᵇ ℂ) :=
    { toFun := fun x ↦ (A x).toBCF
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [map_smul]; rfl }
  let ac := a.mkContinuous ‖A‖ fun x ↦
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.trans_le (A.le_opNorm x)
  let R := (BoundedContinuousFunction.compContinuousCLM ℂ ℝ stripValueProjection).comp ac
  have hRead (ξ : Point → ℂ) (x : StripW1p δ scalarStripRealPlanes 4)
      (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
      (hx : (x.val : Point → ℂ × ℂ × ℂ) =ᵐ[μStrip] stripJet δ ξ) (z : Point)
      (hz : z ∈ Floer.closedStrip) : R x z = ξ z := by
    change A x (closedStripValuePoint z) = ξ z
    rw [hA ξ x hξ hx, closedStripValuePoint_coe hz]
  exact ⟨R, fun x ↦ (boundedValue_ae_unweight δ scalarStripRealPlanes R hRead x).trans
    (stripSobolevValue_ae δ hδ scalarStripRealPlanes 4 x).symm⟩

private theorem norm_scalarStripModeSlice_of_bounded (k : ℤ) (f : Point →ᵇ ℂ) (s : ℝ) :
    ‖scalarStripModeSlice k f s‖ ≤ ‖f‖ := by
  change ‖∫ t, scalarStripModeProbe k f (s, t) ∂ν‖ ≤ _
  have he : (∫ _ : ℝ, ‖f‖ ∂ν) = ‖f‖ := by simp
  rw [← he]
  exact norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ fun t ↦
    (norm_modeProbe_le k f (s, t)).trans (f.norm_coe_le_norm _))

private theorem scalarStripModeSlice_ae_eq {f g : Point → ℂ} (h : f =ᵐ[μStrip] g) (k : ℤ) :
    scalarStripModeSlice k f =ᵐ[volume] scalarStripModeSlice k g := by
  rw [scalarStripMeasure_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with s hs
  change (∫ t, scalarStripModeProbe k f (s, t) ∂ν) = ∫ t, scalarStripModeProbe k g (s, t) ∂ν
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  simp only [modeProbe_eq, ht]

private theorem exists_scalarStripModeSlice_ae_bounded (δ : ℝ) (hδ : 0 ≤ δ)
    (x : StripW1p δ scalarStripRealPlanes 4) :
    ∃ M : ℝ, ∀ k : ℤ, ∀ᵐ s ∂volume,
      ‖scalarStripModeSlice k (stripSobolevValue δ hδ scalarStripRealPlanes 4 x) s‖ ≤ M := by
  obtain ⟨R, hR⟩ := exists_scalarStripBoundedRead δ hδ
  refine ⟨‖R x‖, fun k ↦ ?_⟩
  filter_upwards [scalarStripModeSlice_ae_eq (hR x) k] with s hs
  rw [← hs]
  exact norm_scalarStripModeSlice_of_bounded k (R x) s

private def crossingModePrimitive (a : ℝ) (k : ℤ) (s : ℝ) : ℝ :=
  scalarStripModeRate k * s + scalarStripCrossingPrimitive a s

private theorem contDiff_crossingModePrimitive (a : ℝ) (k : ℤ) :
    ContDiff ℝ ∞ (crossingModePrimitive a k) :=
  (contDiff_const.mul contDiff_id).add (contDiff_integral_from (contDiff_scalarStripCrossing a) 0)

private theorem hasDerivAt_crossingModePrimitive (a : ℝ) (k : ℤ) (s : ℝ) :
    HasDerivAt (crossingModePrimitive a k) (scalarStripModeRate k + scalarStripCrossing a s) s := by
  have h := ((hasDerivAt_id s).const_mul (scalarStripModeRate k)).add
    (hasDerivAt_scalarStripCrossingPrimitive a s)
  change HasDerivAt (fun t ↦ scalarStripModeRate k * t + scalarStripCrossingPrimitive a t)
    (scalarStripModeRate k + scalarStripCrossing a s) s
  convert h using 1
  · rfl
  · rw [mul_one]

private theorem crossingModePrimitive_escapes {a : ℝ} (ha : 0 < a) (hπ : 2 * a ≤ Real.pi)
    {k : ℤ} (hk : k ≠ 0) :
    Tendsto (crossingModePrimitive a k) atBot atBot ∨
      Tendsto (crossingModePrimitive a k) atTop atBot := by
  rcases lt_or_gt_of_ne hk with hk | hk
  · right
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    have hn : scalarStripModeRate k + a < 0 := by
      unfold scalarStripModeRate
      linarith
    have hA : Tendsto (fun s : ℝ ↦ (scalarStripModeRate k + a) * s +
        (scalarStripCrossingPrimitive a 1 - a)) atTop atBot :=
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop_of_neg hn).atBot_add
        tendsto_const_nhds
    apply hA.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [crossingModePrimitive, scalarStripCrossingPrimitive_right a hs]
    ring
  · left
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    have hn : 0 < scalarStripModeRate k - a := by
      unfold scalarStripModeRate
      linarith
    have hA : Tendsto (fun s : ℝ ↦ (scalarStripModeRate k - a) * s +
        (scalarStripCrossingPrimitive a (-1) - a)) atBot atBot :=
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot).const_mul_atBot hn).atBot_add tendsto_const_nhds
    apply hA.congr'
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    rw [crossingModePrimitive, scalarStripCrossingPrimitive_left a hs]
    ring

private theorem exists_scalarStripCrossing_mode_constants {a δ : ℝ} (ha : 0 < a)
    (hπ : 2 * a ≤ Real.pi) (hδ : 0 ≤ δ)
    (x : StripW1p δ scalarStripRealPlanes 4) (hx : scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4 x = 0) :
    ∃ c : ℝ, ∀ k : ℤ, scalarStripModeSlice k (stripSobolevValue δ hδ scalarStripRealPlanes 4 x) =ᵐ[volume]
      fun s ↦ if k = 0 then scalarStripCrossingProfile a s * c else 0 := by
  let v := stripSobolevValue δ hδ scalarStripRealPlanes 4 x
  obtain ⟨M, hM⟩ := exists_scalarStripModeSlice_ae_bounded δ hδ x
  have hMode (k : ℤ) := exists_ae_eq_scalarTrajectory_of_weak (scalarStripModeSlice k v)
    (crossingModePrimitive a k) (fun s ↦ scalarStripModeRate k + scalarStripCrossing a s)
    (locallyIntegrable_scalarStripModeSlice (by norm_num) (Lp.memLp v) k)
    (contDiff_crossingModePrimitive a k) (hasDerivAt_crossingModePrimitive a k) (by
      intro φ hφ hφC
      simpa only [scalarStripCrossingPotential_apply] using scalarStripKernel_mode_weak
        (scalarStripCrossingPotential a ha.le) δ hδ x hx k φ hφ hφC)
  obtain ⟨c, hc⟩ := hMode 0
  refine ⟨c, fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst k
    simpa only [ite_true, crossingModePrimitive, scalarStripModeRate, Int.cast_zero, mul_zero,
      zero_mul, zero_add, scalarStripCrossingProfile] using hc
  · obtain ⟨d, hd⟩ := hMode k
    have hd0 : d = 0 := (crossingModePrimitive_escapes ha hπ hk).elim
      (fun h ↦ scalarTrajectory_coefficient_eq_zero_of_bounded
        (contDiff_crossingModePrimitive a k).continuous h hd (hM k))
      (fun h ↦ scalarTrajectory_coefficient_eq_zero_of_bounded
        (contDiff_crossingModePrimitive a k).continuous h hd (hM k))
    simpa [hk, hd0] using hd

private theorem integrable_modeSlice_probe {f : Point → ℂ} {s : ℝ}
    (hf : Integrable (fun t ↦ f (s, t)) ν) (k : ℤ) :
    Integrable (fun t ↦ scalarStripModeProbe k f (s, t)) ν := by
  have he := ((continuous_modeProbeMultiplier k).comp
    (continuous_const.prodMk continuous_id : Continuous (fun t : ℝ ↦ (s, t)))).aestronglyMeasurable
      (μ := ν)
  exact hf.norm.mono' ((he.mul hf.aestronglyMeasurable).re)
    (ae_of_all _ fun t ↦ norm_modeProbe_le k f (s, t))

private theorem scalarStripModeSlice_sub_smul (k : ℤ) (c : ℝ) (u v : Lp ℂ 4 μStrip) :
    scalarStripModeSlice k (u - c • v : Lp ℂ 4 μStrip) =ᵐ[volume]
      (fun s ↦ scalarStripModeSlice k u s - c * scalarStripModeSlice k v s) := by
  have hLp : ((u - c • v : Lp ℂ 4 μStrip) : Point → ℂ) =ᵐ[μStrip]
      fun z ↦ u z - c • v z := by
    filter_upwards [Lp.coeFn_sub u (c • v), Lp.coeFn_smul c v] with z hz hw
    simpa only [Pi.sub_apply, Pi.smul_apply, hw] using hz
  refine (scalarStripModeSlice_ae_eq hLp k).trans ?_
  filter_upwards [ae_integrable_scalarStripSlice (by norm_num) (Lp.memLp u),
    ae_integrable_scalarStripSlice (by norm_num) (Lp.memLp v)] with s hu hv
  let A (t : ℝ) := scalarStripModeProbe k u (s, t)
  let B (t : ℝ) := scalarStripModeProbe k v (s, t)
  change (∫ t, scalarStripModeProbe k (fun z ↦ u z - c • v z) (s, t) ∂ν) =
    (∫ t, A t ∂ν) - c * ∫ t, B t ∂ν
  calc
    _ = ∫ t, A t - c * B t ∂ν := by
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ by
        simp only [A, B, modeProbe_eq, map_sub, map_smul, smul_eq_mul]
    _ = _ := by
      rw [integral_sub (integrable_modeSlice_probe hu k) ((integrable_modeSlice_probe hv k).const_mul c),
        integral_const_mul]

private theorem scalarStripCrossing_zero_mode_value {a δ : ℝ} (hδ : 0 ≤ δ)
    (x : StripW1p δ scalarStripRealPlanes 4)
    (hx : (x.val : Point → ℂ × ℂ × ℂ) =ᵐ[μStrip]
      stripJet δ (scalarStripModeField 0 (scalarStripCrossingProfile a))) :
    scalarStripModeSlice 0 (stripSobolevValue δ hδ scalarStripRealPlanes 4 x) =ᵐ[volume]
      scalarStripCrossingProfile a := by
  have hValue :
      (stripSobolevValue δ hδ scalarStripRealPlanes 4 x : Point → ℂ) =ᵐ[μStrip]
        fun z ↦ ((scalarStripCrossingProfile a z.1 : ℝ) : ℂ) := by
    filter_upwards [stripSobolevValue_ae δ hδ scalarStripRealPlanes 4 x, hx] with z hz hraw
    rw [hz, hraw]
    simp only [stripJet, Prod.smul_mk, smul_smul]
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]
    simp [scalarStripModeField, scalarStripMode, scalarStripModeRate]
  filter_upwards [scalarStripModeSlice_ae_eq hValue 0] with s hs
  rw [hs]
  change (∫ t, scalarStripModeProbe 0 (fun z ↦ (scalarStripCrossingProfile a z.1 : ℂ)) (s, t) ∂ν) = _
  simp [scalarStripModeProbe]

/-- The actual kernel is precisely a real line, generated by the exponentially
decaying zero transverse mode. -/
theorem scalarStripCrossing_finrank_ker {a δ : ℝ} (ha : 0 < a) (hπ : 2 * a ≤ Real.pi)
    (hδ0 : 0 ≤ δ) (hδa : δ < a) :
    Module.finrank ℝ (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4).ker = 1 := by
  let D := scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4
  let V := stripSobolevValue δ hδ0 scalarStripRealPlanes 4
  obtain ⟨x₀, hx₀, hD₀, hRaw₀⟩ := exists_scalarStripCrossing_kernel_vector ha hδa
  obtain ⟨c₀, hc₀⟩ := exists_scalarStripCrossing_mode_constants ha hπ hδ0 x₀ hD₀
  have hv₀ (k : ℤ) : scalarStripModeSlice k (V x₀) =ᵐ[volume]
      fun s ↦ if k = 0 then scalarStripCrossingProfile a s else 0 := by
    by_cases hk : k = 0
    · subst k
      simpa only [ite_true] using scalarStripCrossing_zero_mode_value hδ0 x₀ hRaw₀
    · simpa [hk] using hc₀ k
  have hKer : D.ker = Submodule.span ℝ {x₀} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := exists_scalarStripCrossing_mode_constants ha hπ hδ0 x hx
      refine ⟨c, ?_⟩
      let v := V x - c • V x₀
      have hv (k : ℤ) : scalarStripModeSlice k v =ᵐ[volume] 0 := by
        filter_upwards [scalarStripModeSlice_sub_smul k c (V x) (V x₀), hc k, hv₀ k] with s hs h1 h0
        change scalarStripModeSlice k v s = 0
        rw [hs, h1, h0]
        split <;> ring
      have v0 : v = 0 := by
        apply Lp.ext
        exact (ae_eq_zero_of_scalarStripModeSlice_eq_zero (by norm_num) (Lp.memLp v) hv).trans
          (Lp.coeFn_zero ℂ 4 μStrip).symm
      apply stripSobolevValue_injective δ hδ0 scalarStripRealPlanes 4
      change V (c • x₀) = V x
      rw [map_smul]
      exact (sub_eq_zero.mp v0).symm
    · rintro ⟨c, rfl⟩
      rw [map_smul]
      change c • D x₀ = 0
      rw [show D x₀ = 0 from hD₀, smul_zero]
  change Module.finrank ℝ D.ker = 1
  rw [hKer]
  exact finrank_span_singleton hx₀

end JainFirst.Native.StripAnalysis

