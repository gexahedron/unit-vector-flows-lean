module

public import JainFirst.Floer.NativeStripC0GradientLimit
public import JainFirst.Floer.NativeStripC0GradientPlane
public import JainFirst.Floer.NativeStripC0GradientRescaling
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble3NativePlane

/-!
# Uniform C0 limits exclude native derivative blow-up

Hofer normalization of a hypothetical derivative blow-up gives either a
nonconstant full-plane limit or a nonconstant half-plane limit. Locally
uniform convergence of the original maps makes every such shrinking-source
limit constant. The argument includes both closed strip edges and uses no
energy bound, no energy quantum and no selection of a different datum.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- A uniformly convergent native sequence cannot retain nonzero
normalization at finite rescaled distance from a closed edge. -/
theorem nativeC0_not_finite_boundary_normalization
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {v₀ : ℂ → M} (hv₀ : ContinuousOn v₀ complexStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v₀ atTop complexStrip)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) {b : ℝ} (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2) : False := by
  have hz₀ : z₀.im = if upper then 1 else 0 := by
    cases upper
    · exact im_eq_zero_of_finite_lower_distance hc hε hε₀ hgap
    · exact im_eq_one_of_finite_upper_distance hc hε hε₀ hgap
  have hzS : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hc (Eventually.of_forall hcS)
  obtain ⟨σ, v, hσ, hnc, hlim⟩ :=
    exists_nonconstant_native_halfPlane_of_finite_boundary_distance hω he he' hL
      upper hlabel rfl u hH hcS hε hε₀ hR hb hgap hscale
  have hg (z : ℂ) (_hz : z ∈ boundaryHalfPlane) :
      Tendsto (fun n ↦ boundaryAffine upper (c (σ n)).re (ε (σ n)) z)
        atTop (𝓝 z₀) := by
    have hs := (continuous_ofReal.tendsto z₀.re).comp
      ((continuous_re.tendsto z₀).comp (hc.comp hσ.tendsto_atTop))
    have heps := (continuous_ofReal.tendsto (0 : ℝ)).comp (hε₀.comp hσ.tendsto_atTop)
    cases upper
    · have htarget : (z₀.re : ℂ) = z₀ := by
        apply Complex.ext <;> simp_all
      simpa only [boundaryAffine, Bool.false_eq_true, ite_false, Complex.ofReal_zero, zero_mul, add_zero,
        Function.comp_def, htarget] using hs.add (heps.mul_const z)
    · have htarget : (z₀.re : ℂ) + Complex.I = z₀ := by
        apply Complex.ext <;> simp_all
      simpa only [boundaryAffine, ite_true, Complex.ofReal_zero, zero_mul, sub_zero, Function.comp_def, htarget] using
        (hs.add_const Complex.I).sub (heps.mul_const z)
  have hmem (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      ∀ᶠ n in atTop, boundaryAffine upper (c (σ n)).re (ε (σ n)) z ∈ complexStrip := by
    have hs : Tendsto (fun n ↦ ε (σ n) * (‖z‖ + 1)) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using (hε₀.comp hσ.tendsto_atTop).mul_const (‖z‖ + 1)
    filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact boundaryAffine_mem_strip upper _ (hε (σ n)).le hn.le
      ⟨hz, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hconst := nativeC0_rescaled_limit_eq_constant hzS (hv₀ z₀ hzS) hval
    he.continuous he.injective hσ.tendsto_atTop hg hmem hlim
  obtain ⟨x, hx, y, hy, hne⟩ := hnc
  exact hne ((hconst x hx).trans (hconst y hy).symm)

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Locally uniform convergence of genuine zero-Hamiltonian strips excludes
embedded derivative blow-up at every finite point of the closed strip. -/
theorem nativeStrip_no_gradient_blowup_of_locallyUniformly
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {v : ℂ → M} (hv : ContinuousOn v complexStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop complexStrip)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop) : False := by
  have hzS : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hlim (Eventually.of_forall hz)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz hzS hlim hblow
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · obtain ⟨σ, w, hσ, hnc, hwlim⟩ :=
      exists_nonconstant_native_plane_of_infinite_boundary_distances he.isEmbedding he'
        (fun n ↦ u (τ n)) hH (hc.comp hτ.tendsto_atTop) hp.1 hp.2
        (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
        ((hτ.tendsto_atTop.eventually hscale).mono fun _ hn ↦ hn.1)
        ((hτ.tendsto_atTop.eventually hscale).mono fun _ hn ↦ hn.2)
    have hg (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) :
        Tendsto (fun n ↦ StableExtraction.planeRescale (c (τ (σ n))) (ε (τ (σ n))) x)
          atTop (𝓝 z₀) := by
      simpa only [StableExtraction.planeRescale, zero_smul, add_zero, Function.comp_def] using
        (hc.comp (hτ.comp hσ).tendsto_atTop).add
          ((hε₀.comp (hτ.comp hσ).tendsto_atTop).smul_const x)
    have hmem (x : ℂ) (_hx : x ∈ (univ : Set ℂ)) :
        ∀ᶠ n in atTop,
          StableExtraction.planeRescale (c (τ (σ n))) (ε (τ (σ n))) x ∈ complexStrip := by
      filter_upwards [nativeC0_eventually_mapsTo_open_strip_of_distances
        (fun n ↦ hε (τ (σ n))) (hp.1.comp hσ.tendsto_atTop)
        (hp.2.comp hσ.tendsto_atTop) (‖x‖ + 1)] with n hn
      exact Ioo_subset_Icc_self (hn (mem_closedBall_zero_iff.2 (by linarith)))
    have hconst := nativeC0_rescaled_limit_eq_constant hzS (hv z₀ hzS) hval
      he.continuous he.injective (hτ.comp hσ).tendsto_atTop hg hmem
      (tendstoLocallyUniformlyOn_univ.2 hwlim)
    obtain ⟨x, y, hne⟩ := hnc
    exact hne ((hconst x (mem_univ _)).trans (hconst y (mem_univ _)).symm)
  · obtain ⟨b, hb, hgap, -⟩ := hl
    exact nativeC0_not_finite_boundary_normalization hω he.isEmbedding he' hj₀ false hL₀
      (fun n ↦ u (τ n)) hH hv (hval.comp_tendsto hτ.tendsto_atTop)
      (fun n ↦ hcS (τ n)) (hc.comp hτ.tendsto_atTop) (fun n ↦ hε (τ n))
      (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hgap
      (hτ.tendsto_atTop.eventually hscale)
  · obtain ⟨b, hb, hgap, -⟩ := ht
    exact nativeC0_not_finite_boundary_normalization hω he.isEmbedding he' hj₁ true hL₁
      (fun n ↦ u (τ n)) hH hv (hval.comp_tendsto hτ.tendsto_atTop)
      (fun n ↦ hcS (τ n)) (hc.comp hτ.tendsto_atTop) (fun n ↦ hε (τ n))
      (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hgap
      (hτ.tendsto_atTop.eventually hscale)

end JainFirst.StripCompactness
