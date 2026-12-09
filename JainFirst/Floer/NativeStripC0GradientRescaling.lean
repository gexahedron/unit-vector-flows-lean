module

public import JainFirst.Floer.NativeStripC0GradientBoundary
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling
import all Mathlib.Analysis.Complex.Basic

import all JainFirst.StripBubble3Boundary

/-!
# Nonconstant finite-distance boundary rescalings

Closed-strip Hofer normalization supplies the native gradient bounds. Finite
distance from an edge in the shrinking scale retains a nonconstant half-plane
limit, independently of any energy budget.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- The finite-distance branch retains a nonconstant limit without an energy premise. -/
theorem exists_nonconstant_native_halfPlane_of_finite_boundary_distance
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.2.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hc : ∀ n, c n ∈ complexStrip)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) {b : ℝ} (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2)
    : ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      (∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ e ∘ (u (σ n)).complexMap ∘
          boundaryAffine upper (c (σ n)).re (ε (σ n)))
        (e ∘ v) atTop boundaryHalfPlane := by
  let d (n : ℕ) := (if upper then 1 - (c n).im else (c n).im) / ε n
  let p (n : ℕ) : ℂ := (d n : ℂ) * I
  have hd (n : ℕ) : 0 ≤ d n := by
    apply div_nonneg _ (hε n).le
    cases upper
    · exact (hc n).1
    · exact sub_nonneg.2 (hc n).2
  have hp (n : ℕ) : p n ∈ boundaryHalfPlane := by simp [p, boundaryHalfPlane, hd n]
  have hp₀ : (b : ℂ) * I ∈ boundaryHalfPlane := by simp [boundaryHalfPlane, hb]
  have hplim : Tendsto p atTop (𝓝 ((b : ℂ) * I)) :=
    (continuous_ofReal.tendsto b |>.comp hgap).mul_const I
  have hgp (n : ℕ) : boundaryAffine upper (c n).re (ε n) (p n) = c n := by
    cases upper <;> apply Complex.ext <;>
      simp [boundaryAffine, p, d, mul_div_cancel₀, (hε n).ne']
  have hbd (m : ℕ) : ∃ C, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 2),
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
          (boundaryAffine upper (c n).re (ε n) z)‖ ≤ C := by
    refine ⟨2, ?_⟩
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hscale, hgap.eventually (gt_mem_nhds (lt_add_one b)),
      hR.eventually_ge_atTop (b + 1 + ((m : ℝ) + 2)), hsmall] with n hn hdn hRn hs z hz
    apply hn.2 _ (boundaryAffine_mem_strip upper (c n).re (hε n).le hs hz)
    have hdist : dist (boundaryAffine upper (c n).re (ε n) (p n))
        (boundaryAffine upper (c n).re (ε n) z) = ε n * ‖p n - z‖ := by
      rw [dist_eq_norm]
      have heq : boundaryAffine upper (c n).re (ε n) (p n) -
          boundaryAffine upper (c n).re (ε n) z =
          (if upper then -(ε n : ℂ) else (ε n : ℂ)) * (p n - z) := by
        cases upper <;> dsimp [boundaryAffine] <;> ring
      rw [heq, norm_mul]
      cases upper <;> simp [abs_of_pos (hε n)]
    have hdistc : dist (c n) (boundaryAffine upper (c n).re (ε n) z) =
        ε n * ‖p n - z‖ :=
      (congrArg (fun q : ℂ ↦ dist q (boundaryAffine upper (c n).re (ε n) z))
        (hgp n).symm).trans hdist
    rw [hdistc]
    apply mul_le_mul_of_nonneg_left _ (hε n).le
    have hpn : ‖p n‖ = d n := by simp [p, abs_of_nonneg (hd n)]
    calc
      ‖p n - z‖ ≤ ‖p n‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ b + 1 + ((m : ℝ) + 2) := by
        rw [hpn]
        exact add_le_add hdn.le (mem_closedBall_zero_iff.1 hz.2)
      _ ≤ R n := hRn
  exact exists_nonconstant_native_halfPlane_of_normalized_derivatives hω he he' hL
    upper hlabel hfixed u hH (s := fun n ↦ (c n).re) (ε := ε)
    hε hε₀ hbd hp hp₀ hplim (hscale.mono fun n hn ↦ by simpa only [hgp] using hn.1)

end JainFirst.StripCompactness
