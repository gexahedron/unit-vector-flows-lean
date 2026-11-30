module

public import JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Pointwise bounds on a strip near one boundary

An adapted chart turns an exponential energy bound on translated half-discs into a bound
for the full coordinate differential. The half-discs must already stay in the chart.
The same estimate applies to the other boundary after reversing both strip coordinates.
-/

public noncomputable section

open Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For an end confined to an adapted chart near the lower boundary, an area bound with rate
`2 * δ` gives a bound on the full coordinate differential with rate `δ`. The radii are
fixed, and the evaluation point may lie anywhere whose `ρ`-ball fits in the smaller disc. -/
theorem exists_eventually_boundaryChart_norm_fderivWithin_le_exp
    {n : ℕ} {L : Set M} {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hL : ψ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set _),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKψ : K ⊆ ψ.target)
    {u : ℂ → M} {r R ρ A δ : ℝ} (hρ : 0 < ρ) (hrR : r < R)
    (hA : 0 ≤ A) (hδ : 0 < δ)
    (hlocal : ∀ᶠ s : ℝ in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball (s : ℂ) R) ∧
      MapsTo u (boundaryHalfPlane ∩ ball (s : ℂ) R) ψ.source ∧
      (∀ y ∈ boundaryHalfPlane ∩ ball (s : ℂ) R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane y Complex.I =
          J (u y) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane y (1 : ℂ))) ∧
      (∀ y ∈ ball (s : ℂ) r, y.im = 0 → u y ∈ L) ∧
      MapsTo (ψ ∘ u) (boundaryHalfPlane ∩ ball (s : ℂ) r) K)
    (harea : ∀ᶠ s : ℝ in atTop, (∫ y in boundaryHalfPlane ∩ ball (s : ℂ) r,
      boundaryAreaDensity form u boundaryHalfPlane y) ≤ A * Real.exp (-(2 * δ) * s)) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ z : ℂ, 0 ≤ z.im → ball z ρ ⊆ ball (s : ℂ) r →
      ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z‖ ≤ C * Real.exp (-δ * s) := by
  obtain ⟨_, _, B, ε, _, _, hB, hε, hmean⟩ :=
    exists_lagrangianBoundaryChart_meanValue hJ ψ hL hstd hK hKψ
  have hscale : Tendsto (fun s : ℝ ↦ (2 * δ) * s) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * δ)).mpr tendsto_id
  have hdecay : Tendsto (fun s : ℝ ↦ A * Real.exp (-(2 * δ) * s)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).const_mul A
  have hsmall := hdecay.eventually (gt_mem_nhds hε)
  let D := B * A / (Real.pi * ρ ^ 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨Real.sqrt D + 1, by positivity, ?_⟩
  filter_upwards [hlocal, harea, hsmall] with s hs hE hsE
  rintro z hz hball
  obtain ⟨hu, hmaps, hcr, hbound, hK'⟩ := hs
  have h := ((hmean (show (s : ℂ).im = 0 by simp) hz hρ hrR hball
    hu hmaps hcr hbound hK').2.2 (hE.trans_lt hsE)).2
  let f := ‖fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z‖
  have hden : 0 < Real.pi * ρ ^ 2 := by positivity
  have hsq : f ^ 2 ≤ D * Real.exp (-(2 * δ) * s) := by
    have h' := h.trans (mul_le_mul_of_nonneg_left hE hB.le)
    calc
      f ^ 2 ≤ B * (A * Real.exp (-(2 * δ) * s)) / (Real.pi * ρ ^ 2) :=
        (le_div_iff₀ hden).mpr (by simpa only [f, mul_comm (f ^ 2)] using h')
      _ = D * Real.exp (-(2 * δ) * s) := by simp only [D, div_eq_mul_inv]; ring
  have hexp : Real.exp (-δ * s) ^ 2 = Real.exp (-(2 * δ) * s) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq' : f ^ 2 ≤ (Real.sqrt D * Real.exp (-δ * s)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hD, hexp]
  have hf : f ≤ Real.sqrt D * Real.exp (-δ * s) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
  exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end JainFirst
