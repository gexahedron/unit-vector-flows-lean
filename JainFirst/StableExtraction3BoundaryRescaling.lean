module

public import JainFirst.StableExtraction3NormalizedBoundary
public import JainFirst.StableExtraction3HalfPlaneLimit
public import JainFirst.StableExtraction2HalfPlane

import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# A nonconstant limit in the finite-distance Hofer branch

The normalized centres and scales are the output of the closed-source Hofer
lemma. When normalized boundary distance has a finite limit, rotated Cayley
coordinates put the curves on the fixed closed half-plane. The Hofer bound
supplies their compact first-derivative bounds. C¹ extraction retains a positive
derivative at the moving normalization points, so the smooth limit is nonconstant.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- The finite normalized boundary-distance branch of Hofer rescaling produces
a nonconstant smooth half-plane limit, its Cauchy–Riemann equation, Lagrangian
trace, embedded local C¹ convergence and all compact-subset area limits. -/
theorem exists_nonconstant_halfPlane_limit_of_normalized_disc_rescaling
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {b : ℝ}
    (hc : ∀ n, c n ∈ Floer.closedDisc) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop) (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖ = 1 ∧
      ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc y‖ ≤ 2) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v boundaryHalfPlane ∧
      (∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y) ∧
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z I =
          J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → v z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val ∘
        halfPlaneRescale (boundaryDirection (c (σ n))) (ε (σ n))) (e ∘ v)
          atTop boundaryHalfPlane ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val ∘
        halfPlaneRescale (boundaryDirection (c (σ n))) (ε (σ n))) boundaryHalfPlane)
        (fderivWithin ℝ (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane ∧
      ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
        Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form
          ((u (σ n)).val ∘ halfPlaneRescale (boundaryDirection (c (σ n))) (ε (σ n)))
            boundaryHalfPlane z) atTop
          (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z)) := by
  let g (n : ℕ) := halfPlaneRescale (boundaryDirection (c n)) (ε n)
  let w (n : ℕ) := (u n).val ∘ g n
  let p (n : ℕ) := halfPlaneNormalizationPoint ‖c n‖ (ε n)
  have hm (n : ℕ) : MapsTo (g n) boundaryHalfPlane Floer.closedDisc :=
    mapsTo_halfPlaneRescale (norm_boundaryDirection _) (hε n).le
  have hdiff (n : ℕ) (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      DifferentiableAt ℂ (g n) z := (hasDerivAt_halfPlaneRescale (hε n).le hz).differentiableAt
  have hu (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (w n) boundaryHalfPlane :=
    ((u n).val.smooth.of_le (by norm_num)).comp
      ((contDiffOn_halfPlaneRescale (hε n).le).of_le (by simp)).contMDiffOn (hm n)
  have hcr (n : ℕ) (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (w n) boundaryHalfPlane z I =
        J n (w n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (w n) boundaryHalfPlane z (1 : ℂ)) :=
    cauchyRiemann_comp_complex ((uniqueDiffOn_setOfPred_le_im 0) z hz) (hm n) (hdiff n z hz)
      ((u n).val.smooth.mdifferentiableOn (by simp) _ (hm n hz))
      ((u n).cr_on_closedDisc _ (hm n hz))
  have hwL (n : ℕ) (z : ℂ) (hz : z.im = 0) : w n z ∈ range j :=
    (u n).val.boundary (halfPlaneRescale_mem_discBoundary (norm_boundaryDirection _) hz)
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane z‖ =
        ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (g n z)‖ * ‖deriv (g n) z‖ := by
    simpa only [w, Function.comp_assoc, boundaryHalfPlane] using norm_fderivWithin_comp_complex
      ((uniqueDiffOn_setOfPred_le_im 0) z hz) (hm n) (hdiff n z hz)
      ((contMDiffOn_iff_contDiffOn.1
        ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
          ((u n).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)))).differentiableOn_one
            _ (hm n hz))
  have hbound : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
      ∃ C, ∀ᶠ n in atTop, ∀ z ∈ K, ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane z‖ ≤ C := by
    intro K hK hKS
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hlocal := eventually_halfPlaneRescale_mem_hoferBall hc
      (fun n ↦ norm_boundaryDirection (c n))
      (fun n ↦ (norm_smul_boundaryDirection (c n)).symm) hε hgap hR r
    refine ⟨4, ?_⟩
    filter_upwards [hscale, hlocal] with n hn hnear z hz
    rw [hnorm n z (hKS hz)]
    have hd := norm_deriv_halfPlaneRescale_le (norm_boundaryDirection (c n)) (hε n).le (hKS hz)
    have hh := hn.2 _ (hm n (hKS hz)) (hnear z ⟨hKS hz, hr hz⟩)
    calc
      _ ≤ ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (g n z)‖ * (2 * ε n) :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = 2 * (ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (g n z)‖) := by ring
      _ ≤ 4 := by linarith
  have hp (n : ℕ) : p n ∈ boundaryHalfPlane := halfPlaneNormalizationPoint_mem
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 (hc n)⟩ (hε n)
  have hnormp : ∀ᶠ n in atTop,
      (1 / 2 : ℝ) ≤ ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane (p n)‖ := by
    filter_upwards [hscale] with n hn
    have heq : g n (p n) = c n :=
      (halfPlaneRescale_normalizationPoint (norm_nonneg _) (hε n)).trans
        (norm_smul_boundaryDirection (c n))
    rw [hnorm n (p n) (hp n), heq]
    rw [show ‖deriv (g n) (p n)‖ = ε n * (1 + ‖c n‖) ^ 2 / 2 from
      norm_deriv_halfPlaneRescale_normalizationPoint (norm_boundaryDirection _)
        ⟨norm_nonneg _, mem_closedBall_zero_iff.1 (hc n)⟩ (hε n)]
    calc
      _ = (ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖) *
          ((1 + ‖c n‖) ^ 2 / 2) := by ring
      _ = (1 + ‖c n‖) ^ 2 / 2 := by rw [hn.1, one_mul]
      _ ≥ 1 / 2 := by nlinarith [norm_nonneg (c n)]
  have hp₀ : I * (b / 2 : ℝ) ∈ boundaryHalfPlane := by
    change 0 ≤ (I * (b / 2 : ℝ)).im
    simpa using div_nonneg hb (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [w, g, Function.comp_assoc] using
    exists_nonconstant_smooth_halfPlane_limit_of_normalized_derivatives he he' hL hJ₀ hconv
      hu hcr hwL hbound hp hp₀
      (tendsto_halfPlaneNormalizationPoint_of_finite_distance hε hε₀ hgap)
      (by norm_num : (0 : ℝ) < 1 / 2) hnormp

end JainFirst.StableExtraction
