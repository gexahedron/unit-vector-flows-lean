module

public import JainFirst.StableExtraction3BoundaryRescaling
public import JainFirst.StableExtraction2Bubbles
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Area accounting for a normalized boundary bubble

Each Cayley pullback is an injective holomorphic source change, so its area on a
compact half-plane window is at most the original disc area. The extracted C¹
limit therefore has finite total area within that same budget. With closedness
of the ambient form, the proved boundary removal theorem compactifies it to a
nonconstant disc. At the minimal positive disc area the bubble has full area.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

/-- The rescaled rotated Cayley map is injective on the closed upper half-plane. -/
theorem injOn_halfPlaneRescale {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    InjOn (halfPlaneRescale ζ ε) boundaryHalfPlane := by
  have hζne : ζ ≠ 0 := by
    intro h
    simp [h] at hζ
  have hεne : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  intro z hz w hw h
  have hzi : 0 ≤ ((ε : ℂ) * z).im := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
      mul_nonneg hε.le (show 0 ≤ z.im from hz)
  have hwi : 0 ≤ ((ε : ℂ) * w).im := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
      mul_nonneg hε.le (show 0 ≤ w.im from hw)
  have hcross := (div_eq_div_iff
    (add_I_ne_zero_of_im_nonneg hzi) (add_I_ne_zero_of_im_nonneg hwi)).1 h
  have heq : (2 * I * ζ * (ε : ℂ)) * (z - w) = 0 := by
    linear_combination -hcross
  have hn : 2 * I * ζ * (ε : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hζne) hεne
  exact sub_eq_zero.1 ((mul_eq_zero.1 heq).resolve_left hn)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  {form : SmoothTwoForm Iₘ M} {J : SmoothAlmostComplexStructure Iₘ M}

/-- The area of a rescaled disc on each compact half-plane window is bounded by
the entire original disc area. It is an ordinary change-of-variables estimate. -/
theorem setIntegral_halfPlaneRescale_areaDensity_le
    {L : Set M} (u : Floer.HolomorphicDisc Iₘ L J) (hJ : form.Tames J)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane) :
    (∫ z in K, boundaryAreaDensity form (u.val ∘ halfPlaneRescale ζ ε)
      boundaryHalfPlane z) ≤ u.val.area form := by
  let g := halfPlaneRescale ζ ε
  have hm := mapsTo_halfPlaneRescale hζ hε.le
  have hd (z : ℂ) (hz : z ∈ K) : DifferentiableAt ℂ g z :=
    (hasDerivAt_halfPlaneRescale hε.le (hKS hz)).differentiableAt
  calc
    _ = ∫ z in K, ‖deriv g z‖ ^ 2 • boundaryAreaDensity form u.val Floer.closedDisc (g z) := by
      apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      exact boundaryAreaDensity_comp_complex form
        ((uniqueDiffOn_setOfPred_le_im 0) z (hKS hz)) hm (hd z hz)
        (u.val.smooth.mdifferentiableOn (by simp) _ (hm (hKS hz)))
    _ = ∫ z in g '' K, boundaryAreaDensity form u.val Floer.closedDisc z :=
      (integral_image_eq_integral_norm_deriv_sq_smul hd hK.measurableSet
        ((injOn_halfPlaneRescale hζ hε).mono hKS) _).symm
    _ ≤ u.val.area form := by
      apply setIntegral_mono_set u.val.integrableOn_areaDensity
      · exact ae_restrict_of_forall_mem measurableSet_closedBall
          (fun z hz ↦ u.areaDensity_nonneg hJ hz)
      · exact Eventually.of_forall (image_subset_iff.2 fun z hz ↦ hm (hKS hz))

variable [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [CompactSpace M]
  {F H' N W : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {hω : form.IsNondegenerate} {j : N → M}

/-- At the minimal disc area, normalized finite-distance Hofer rescaling gives
a nonconstant disc of exactly that area. The nonconstant half-plane and its local
area limits are constructed, and finite total area is proved. Closedness is explicit. -/
theorem exists_full_area_disc_of_normalized_boundary_rescaling
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hclosed : form.IsClosed) (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n)) {A : ℝ}
    (harea : ∀ n, (u n).val.area form ≤ A)
    (hdisc : ∀ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant → A ≤ d.val.area form)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {b : ℝ}
    (hc : ∀ n, c n ∈ Floer.closedDisc) (hε : ∀ n, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hR : Tendsto R atTop atTop) (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖ = 1 ∧
      ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc y‖ ≤ 2) :
    ∃ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant ∧ d.val.area form = A := by
  obtain ⟨σ, v, _, hv, hnc, hcr, hvL, _, _, hlim⟩ :=
    exists_nonconstant_halfPlane_limit_of_normalized_disc_rescaling he he' hL hJ₀ hconv
      u hc hε hε₀ hR hb hgap hscale
  apply exists_full_area_disc_of_halfPlane_local_area_limits hω hclosed hJ₀ hL hdisc
    hv hcr hvL hnc hlim
  intro K hK hKS
  exact Eventually.of_forall fun n ↦
    (setIntegral_halfPlaneRescale_areaDensity_le (u (σ n)) (hJ (σ n))
      (norm_boundaryDirection _) (hε (σ n)) hK hKS).trans (harea (σ n))

end JainFirst.StableExtraction
