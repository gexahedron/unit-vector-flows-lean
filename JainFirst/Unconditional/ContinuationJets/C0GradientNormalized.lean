module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingPlaneLimit
public import JainFirst.Unconditional.ContinuationBubbles.RescalingHalfPlaneLimit
public import JainFirst.Floer.NativeStripC0GradientLimit
import all JainFirst.StripCompactnessRescaling

/-!
# Uniform value convergence excludes normalized graph blow-up

This is the local analytic input for continuation recovery jets. A normalized
blow-up of the actual homogeneous continuation graph has a smooth plane or
closed-half-plane limit with derivative norm one. The supplied locally uniform
value convergence forces that same limit to be constant. There is no energy,
gradient, index, higher-jet, or replacement-subsequence premise.

The target need not be compact: only the original local graph image lies in a
compact set. The theorem is therefore usable in a tame open graph neighborhood.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ W] in
/-- The actual normalized whole-plane graph cannot occur in a locally
uniformly convergent sequence. Only its original local source window is used. -/
theorem not_normalized_plane_of_locallyUniformly
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (J : SmoothAlmostComplexStructure I M)
    {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
    (hz₀ : z₀ ∈ complexStrip)
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
    (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 z₀))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
  obtain ⟨σ, v, hσ, -, -, hNorm, -, hValues, -, -⟩ :=
    exists_smooth_plane_graph_limit_of_normalized he he' J hw hCR hK hConf
      hc hb ht hε hε₀ hR hShrink hScale
  have hz : z₀ ∈ complexStrip ∩ ball z₀ 1 := ⟨hz₀, mem_ball_self one_pos⟩
  have hg (z : ℂ) (_hz : z ∈ (univ : Set ℂ)) :
      Tendsto (fun n ↦ StableExtraction.planeRescale (c (σ n)) (ε (σ n)) z)
        atTop (𝓝 z₀) := by
    simpa only [StableExtraction.planeRescale, zero_smul, add_zero, Function.comp_def] using
      (hc.comp hσ.tendsto_atTop).add ((hε₀.comp hσ.tendsto_atTop).smul_const z)
  have hmem (z : ℂ) (_hz : z ∈ (univ : Set ℂ)) :
      ∀ᶠ n in atTop,
        StableExtraction.planeRescale (c (σ n)) (ε (σ n)) z ∈ complexStrip ∩ ball z₀ 1 := by
    filter_upwards [eventually_mapsTo_plane_rescaling (fun n ↦ hε (σ n))
      (hb.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop) (‖z‖ + 1),
      (hg z (mem_univ _)).eventually (ball_mem_nhds z₀ one_pos)] with n hS hB
    exact ⟨hS (mem_closedBall_zero_iff.2 (by linarith)), hB⟩
  have hConst := nativeC0_rescaled_limit_eq_constant hz (hv₀ z₀ hz) hval
    he.continuous he.injective hσ.tendsto_atTop hg hmem
    (tendstoLocallyUniformlyOn_univ.2 hValues)
  have heq : e ∘ v = fun _ ↦ e (v₀ z₀) :=
    funext fun z ↦ congrArg e (hConst z (mem_univ _))
  rw [heq, fderiv_const_apply, norm_zero] at hNorm
  exact zero_ne_one hNorm

variable {F H' N : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- The same exclusion includes both boundary edges and a zero limiting
rescaled distance to the edge. The normalized derivative is taken within the
closed half-plane, so no extension through a boundary is assumed. -/
theorem not_normalized_halfPlane_of_locallyUniformly
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
    {j : N → M} (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
    (J : SmoothAlmostComplexStructure I M) (hTame : form.Tames J)
    (upper : Bool) {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    (hTrace : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 →
      z.im = (if upper then 1 else 0) → w n z ∈ range j)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
    (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    {b : ℝ} (hb : 0 ≤ b)
    (hGap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
  have hz₀ : z₀.im = if upper then 1 else 0 := by
    cases upper
    · exact im_eq_zero_of_finite_lower_distance hc hε hε₀ hGap
    · exact im_eq_one_of_finite_upper_distance hc hε hε₀ hGap
  have hzS : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hc (Eventually.of_forall hcS)
  have hz : z₀ ∈ complexStrip ∩ ball z₀ 1 := ⟨hzS, mem_ball_self one_pos⟩
  obtain ⟨σ, v, hσ, -, -, -, hNorm, -, hValues, -, -⟩ :=
    exists_smooth_halfPlane_graph_limit_of_normalized he he' hL hC J hTame upper
      hw hCR hTrace hK hConf hcS hc hε hε₀ hR hShrink hb hGap hScale
  have hg (z : ℂ) (_hz : z ∈ HP) :
      Tendsto (fun n ↦ boundaryAffine upper (c (σ n)).re (ε (σ n)) z)
        atTop (𝓝 z₀) := by
    have hs := (continuous_ofReal.tendsto z₀.re).comp
      ((continuous_re.tendsto z₀).comp (hc.comp hσ.tendsto_atTop))
    have heps := (continuous_ofReal.tendsto (0 : ℝ)).comp (hε₀.comp hσ.tendsto_atTop)
    cases upper
    · have htarget : (z₀.re : ℂ) = z₀ := by
        apply Complex.ext <;> simp_all
      simpa only [boundaryAffine, Bool.false_eq_true, ite_false, Complex.ofReal_zero,
        zero_mul, add_zero, Function.comp_def, htarget] using hs.add (heps.mul_const z)
    · have htarget : (z₀.re : ℂ) + Complex.I = z₀ := by
        apply Complex.ext <;> simp_all
      simpa only [boundaryAffine, ite_true, Complex.ofReal_zero, zero_mul, sub_zero,
        Function.comp_def, htarget] using (hs.add_const Complex.I).sub (heps.mul_const z)
  have hmem (z : ℂ) (hzHP : z ∈ HP) :
      ∀ᶠ n in atTop,
        boundaryAffine upper (c (σ n)).re (ε (σ n)) z ∈ complexStrip ∩ ball z₀ 1 := by
    have hs : Tendsto (fun n ↦ ε (σ n) * (‖z‖ + 1)) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using (hε₀.comp hσ.tendsto_atTop).mul_const (‖z‖ + 1)
    filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (hg z hzHP).eventually (ball_mem_nhds z₀ one_pos)] with n hn hB
    exact ⟨boundaryAffine_mem_strip upper _ (hε (σ n)).le hn.le
      ⟨hzHP, mem_closedBall_zero_iff.2 (by linarith)⟩, hB⟩
  have hConst := nativeC0_rescaled_limit_eq_constant hz (hv₀ z₀ hz) hval
    he.continuous he.injective hσ.tendsto_atTop hg hmem hValues
  have hp : (b : ℂ) * Complex.I ∈ HP := by simp [boundaryHalfPlane, hb]
  have heq : EqOn (e ∘ v) (fun _ ↦ e (v₀ z₀)) HP :=
    fun z hz' ↦ congrArg e (hConst z hz')
  rw [fderivWithin_congr heq (heq hp), fderivWithin_const_apply, norm_zero] at hNorm
  exact zero_ne_one hNorm

end JainFirst.Unconditional.ContinuationJets
