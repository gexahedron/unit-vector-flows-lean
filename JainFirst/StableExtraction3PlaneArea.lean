module

public import JainFirst.StableExtraction3PlaneRescaling
public import JainFirst.StableExtraction2Bubbles
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Area control and exclusion of the plane branch

Compact area convergence only needs eventual regularity on each source window.
Injective change of variables bounds each rescaled compact area by the original
disc area. The extracted nonconstant plane therefore contradicts the strict
sphere gap when the form is symplectic.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]

/-- Every compact area of an affine rescaling is eventually bounded by the area
of the original disc when normalized distance to the boundary tends to infinity. -/
theorem eventually_setIntegral_planeRescale_areaDensity_le
    {form : SmoothTwoForm Iₘ M} {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) {L : Set M}
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ L (J n))
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop atTop)
    {K : Set ℂ} (hK : IsCompact K) :
    ∀ᶠ n in atTop,
      (∫ z in K, boundaryAreaDensity form ((u n).val ∘ planeRescale (c n) (ε n))
        univ z) ≤ (u n).val.area form := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let U := ball (0 : ℂ) (|r| + 1)
  have hKU : K ⊆ U := fun z hz ↦ mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 (hr hz)).trans_lt (by linarith [le_abs_self r]))
  filter_upwards [eventually_mapsTo_rescaled_ball_disc hε hgap (|r| + 1)] with n hn
  let g := planeRescale (c n) (ε n)
  have hm : MapsTo g U Floer.closedDisc := hn.mono_left ball_subset_closedBall
  have hd (z : ℂ) : DifferentiableAt ℂ g z :=
    (hasDerivAt_planeRescale _ _ z).differentiableAt
  have hinj : Injective g := by
    intro z w h
    have h' := congrArg (fun q : ℂ ↦ (ε n)⁻¹ • (q - c n)) h
    simpa [g, planeRescale, smul_smul, (hε n).ne'] using h'
  calc
    _ = ∫ z in K, ‖deriv g z‖ ^ 2 •
        boundaryAreaDensity form (u n).val Floer.closedDisc (g z) := by
      refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
      simpa only [boundaryAreaDensity,
        mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hKU hz)), mfderivWithin_univ] using
        boundaryAreaDensity_comp_complex form (isOpen_ball.uniqueDiffOn z (hKU hz)) hm
          (hd z) ((u n).val.smooth.mdifferentiableOn (by simp) _ (hm (hKU hz)))
    _ = ∫ z in g '' K, boundaryAreaDensity form (u n).val Floer.closedDisc z :=
      (integral_image_eq_integral_norm_deriv_sq_smul (fun z _ ↦ hd z)
        hK.measurableSet hinj.injOn _).symm
    _ ≤ (u n).val.area form := by
      apply setIntegral_mono_set (u n).val.integrableOn_areaDensity
      · exact ae_restrict_of_forall_mem measurableSet_closedBall
          (fun z hz ↦ (u n).areaDensity_nonneg (hJ n) hz)
      · exact Eventually.of_forall (image_subset_iff.2 fun z hz ↦ hm (hKU hz))

variable [Iₘ.Boundaryless] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Embedded C¹ convergence on the plane gives compact area convergence when
the sequence is only eventually C¹ on each window. No global sequence regularity is needed. -/
theorem tendsto_plane_area_of_eventual_regularity_and_embedded_C1
    (form : SmoothTwoForm Iₘ M) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu : ∀ r : ℝ, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 (u n) (ball 0 r))
    (hv : ContMDiff 𝓘(ℝ, ℂ) Iₘ 1 v)
    (hval : TendstoLocallyUniformly (fun n ↦ e ∘ u n) (e ∘ v) atTop)
    (hder : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (e ∘ u n)) (fderiv ℝ (e ∘ v)) atTop)
    {K : Set ℂ} (hK : IsCompact K) :
    Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u n) univ z) atTop
      (𝓝 (∫ z in K, boundaryAreaDensity form v univ z)) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let U := ball (0 : ℂ) (|r| + 1)
  have hKU : K ⊆ U := fun z hz ↦ mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 (hr hz)).trans_lt (by linarith [le_abs_self r]))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu (|r| + 1))
  have hs : StrictMono (fun n : ℕ ↦ n + N) := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hvalU := (tendstoLocallyUniformlyOn_univ.2
    (hval.comp_tendsto hs.tendsto_atTop)).mono (subset_univ U)
  have hderU := (tendstoLocallyUniformlyOn_univ.2
    (hder.comp_tendsto hs.tendsto_atTop)).mono (subset_univ U)
  have hdU : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ u (n + N)) U)
      (fderivWithin ℝ (e ∘ v) U) atTop U :=
    (hderU.congr (fun n z hz ↦
      (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)).symm)).congr_right
        (fun z hz ↦ (fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)).symm)
  have hlim := tendsto_setIntegral_areaDensity_of_embedded_C1 form he he'
    isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn Subset.rfl
    (fun n ↦ hN (n + N) (Nat.le_add_left _ _)) hv.contMDiffOn hvalU hdU hK hKU
  have hread (f : ℂ → M) :
      (∫ z in K, boundaryAreaDensity form f (ball 0 (|r| + 1)) z) =
        ∫ z in K, boundaryAreaDensity form f univ z :=
    setIntegral_congr_fun hK.measurableSet fun z hz ↦ by
      simp only [boundaryAreaDensity,
        mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hKU hz)), mfderivWithin_univ]
  exact (tendsto_add_atTop_iff_nat N).1 (by simpa only [hread] using hlim)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [CompactSpace M]

/-- A strict sphere gap rules out the infinite-distance Hofer branch. The plane
limit, its nonconstancy, its finite total area and its compactification are all proved. -/
theorem not_infinite_distance_normalized_disc_rescaling_of_sphere_gap
    {form : SmoothTwoForm Iₘ M} (hω : form.IsSymplectic)
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hconv : ∀ p : M, ∀ y ∈ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    {L : Set M} (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ L (J n)) {A : ℝ}
    (harea : ∀ n, (u n).val.area form ≤ A)
    (hsphere : ∀ s : Floer.HolomorphicSphere J₀,
      (∃ x y, s.val x ≠ s.val y) → A < s.area form)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hR : Tendsto R atTop atTop)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop atTop)
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc (c n)‖ = 1 ∧
      ∀ y ∈ Floer.closedDisc, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc y‖ ≤ 2) : False := by
  obtain ⟨σ, v, hσ, hv, hnc, hcr, hval, hder⟩ :=
    exists_nonconstant_plane_limit_of_normalized_disc_rescaling he he' hconv u hε hR hgap hscale
  have hconst := plane_constant_of_local_area_limits_of_sphere_gap hω hJ₀ hsphere
    (hv.of_le (by simp)) hcr
    (fun K hK ↦ tendsto_plane_area_of_eventual_regularity_and_embedded_C1 form he he'
      (fun r ↦ (hσ.tendsto_atTop.eventually
        (eventually_mapsTo_rescaled_ball_disc hε hgap r)).mono fun n hn ↦
        ((u (σ n)).val.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
          (by
            change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1
              (fun z : ℂ ↦ c (σ n) + ε (σ n) • z) (ball 0 r)
            exact contMDiffOn_iff_contDiffOn.2 (by fun_prop))
          (hn.mono_left ball_subset_closedBall))
      (hv.of_le (by simp)) hval hder hK)
    (fun K hK ↦ (hσ.tendsto_atTop.eventually
      (eventually_setIntegral_planeRescale_areaDensity_le hJ u hε hgap hK)).mono
        fun n hn ↦ hn.trans (harea (σ n)))
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy (hconst x y)

end JainFirst.StableExtraction
