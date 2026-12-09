module

public import JainFirst.CompactnessG3aPlanes
import all JainFirst.CompactnessG3aPlanes

/-!
# Confined area gap for planes along a converging family

Confined copy of `JainFirst.exists_eventually_pos_plane_area_gap` (CompactnessG3aPlanes). The base proof covers the
whole compact target by chart patches and uses a Whitney embedding. Here the target may be noncompact: the patches
cover only a compact set `K`, the embedding `e` is given, and the plane is required to take values in `K`. Hofer's
first-exit point of the plane lies in `K`, which is the only point at which the uniform estimate is applied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section Global

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {Js : OnePoint ℕ → SmoothAlmostComplexStructure I M}

/-- Confined copy of the private `exists_uniform_interior_estimate` of CompactnessG3aPlanes: the chart patches
cover the compact set `K` instead of the whole target, and the estimate is stated at centres mapped into `K`. -/
private theorem exists_uniform_interior_estimate_confined (hJ : ∀ p, form.Tames (Js p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R → u z ∈ K →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        Js p (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      MapsTo u (ball z R) (e ⁻¹' ball (e (u z)) η) →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      (∫ w in ball z r, boundaryAreaDensity form u univ w) < d →
      r ^ 2 * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤
        B * ∫ w in ball z r, boundaryAreaDensity form u univ w := by
  choose U hU hxU δ hδ B hB hmv using fun x : M ↦
    exists_eventually_uniform_interior_area_estimate he hJ x (hconv x)
  have hcover : K ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨η, hη, d, hd, B₀, hB₀, hev⟩ :=
    exists_eventually_uniform_chart_patches hemb hK hU hcover hδ hB hmv
  refine ⟨η, hη, d, hd, B₀, hB₀, ?_⟩
  filter_upwards [hev] with p hp
  intro u z r R hr hrR huz hu hcr hmap hint hsmall
  obtain ⟨x, hx, hdδ, hBB, hloc⟩ := hp (u z) huz
  refine (hloc hr hrR hu (hmap.mono_right hx) hcr hint (hsmall.trans_le hdδ)).trans
    (mul_le_mul_of_nonneg_right hBB (setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_))
  exact areaDensity_nonneg (S := univ) (u := u) (z := w) (hJ p)
    (by simpa only [mfderivWithin_univ] using hcr w (ball_subset_ball hrR.le hw))

/-- Confined copy of `JainFirst.exists_eventually_pos_plane_area_gap`. A convergent tame family has a common
positive area gap on a tail for nonconstant entire pseudoholomorphic planes of finite symplectic area with values
in the compact set `K`. The target need not be compact; the given embedding `e` replaces the Whitney embedding. -/
theorem exists_eventually_pos_plane_area_gap_confined (hJ : ∀ p, form.Tames (Js p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = Js p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      Integrable (boundaryAreaDensity form u univ) →
      (∀ z, u z ∈ K) →
      (¬ ∃ x, EqOn u (fun _ ↦ x) univ) →
      ε ≤ ∫ z, boundaryAreaDensity form u univ z := by
  obtain ⟨η, hη, d, hd, B, hB, hmv⟩ :=
    exists_uniform_interior_estimate_confined hJ hconv hemb he hK
  let c := η / 4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min d ((c / 2) ^ 2 / B), lt_min hd (by positivity), ?_⟩
  filter_upwards [hmv] with p hmv
  intro u hu hCR hInt huK hnc
  let f := e ∘ u
  have hf : ContDiff ℝ 1 f :=
    contMDiff_iff_contDiff.mp ((he.of_le (by simp)).comp (hu.of_le (by norm_num)))
  have hn : ¬ ∃ x, EqOn f (fun _ ↦ x) univ := by
    rintro ⟨x, hx⟩
    exact hnc ⟨u 0, fun z hz ↦ hemb.injective ((hx hz).trans (hx (mem_univ 0)).symm)⟩
  obtain ⟨y, -, r, hr, hyr, hclose⟩ := exists_firstExit_scale isClosed_univ convex_univ
    uniqueDiffOn_univ hf.contDiffOn hn hc
  rw [fderivWithin_univ] at hyr
  have huU : MapsTo u (ball y r) (e ⁻¹' ball (e (u y)) η) := fun z hz ↦ by
    change dist (f z) (f y) < η
    exact (hclose z ⟨mem_univ z, ball_subset_closedBall hz⟩).trans_lt (by dsimp [c]; linarith)
  let a := boundaryAreaDensity form u univ
  have ha (z : ℂ) : 0 ≤ a z := areaDensity_nonneg (hJ p) (by simpa using hCR z)
  have hint : IntegrableOn a (ball y (r / 2)) := hInt.integrableOn
  have hmono : ∫ z in ball y (r / 2), a z ≤ ∫ z, a z :=
    setIntegral_le_integral hInt (Eventually.of_forall ha)
  by_contra! hsmall
  have hsmall' : (∫ z in ball y (r / 2), a z) < d := hmono.trans_lt
    (hsmall.trans_le (min_le_left _ _))
  have hloc := hmv (half_pos hr) (by linarith : r / 2 < r) (huK y) hu.contMDiffOn
    (fun z _ ↦ hCR z) huU hint hsmall'
  have hloc' : (c / 2) ^ 2 ≤ B * ∫ z, a z := calc
    (c / 2) ^ 2 = (r / 2) ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by rw [← hyr]; ring
    _ ≤ B * ∫ z in ball y (r / 2), a z := hloc
    _ ≤ B * ∫ z, a z := mul_le_mul_of_nonneg_left hmono hB.le
  exact (not_le_of_gt (lt_of_lt_of_le hsmall (min_le_right _ _)))
    ((div_le_iff₀ hB).2 (by simpa only [mul_comm B] using hloc'))

end Global

end JainFirst.Unconditional.CrossBlock.Confined
