module

public import JainFirst.CompactnessG3aCharts
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Hofer
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Uniform area gaps along a converging family

A finite cover of the target and the Lagrangian makes the local mean-value estimates
uniform along a tail of the family. Hofer's lemma selects a source ball on which the
derivative and the radius have a prescribed product.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

private theorem exists_firstExit_scale
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {f : ℂ → W} (hf : ContDiffOn ℝ 1 f S) (hn : ¬ ∃ x, EqOn f (fun _ ↦ x) S)
    {c : ℝ} (hc : 0 < c) :
    ∃ y ∈ S, ∃ r > 0, r * ‖fderivWithin ℝ f S y‖ = c ∧
      ∀ z ∈ S ∩ closedBall y r, dist (f z) (f y) ≤ 2 * c := by
  let d (z : ℂ) := ‖fderivWithin ℝ f S z‖
  have hd : ContinuousOn d S := (hf.continuousOn_fderivWithin huniq le_rfl).norm
  have hdnonneg (z : ℂ) : 0 ≤ d z := norm_nonneg _
  have hx : ∃ x ∈ S, 0 < d x := by
    by_contra! h0
    apply hn
    obtain ⟨x, hx⟩ : S.Nonempty := by
      by_contra h
      exact hn ⟨0, fun z hz ↦ (h ⟨z, hz⟩).elim⟩
    refine ⟨f x, fun z hz ↦ dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
    simpa [dist_eq_norm] using hconv.norm_image_sub_le_of_norm_fderivWithin_le
      hf.differentiableOn_one h0 hx hz
  obtain ⟨x, hx, hxpos⟩ := hx
  have : CompleteSpace S := hS.completeSpace_coe
  obtain ⟨s, hs, y, -, -, hprod, hbound⟩ :=
    hofer (X := S) ⟨x, hx⟩ (c / d x) (div_pos hc hxpos) hd.domRestrict
      (fun z ↦ hdnonneg z)
  have hsprod : c ≤ s * d y := by simpa [div_mul_cancel₀ _ hxpos.ne'] using hprod
  have hy : 0 < d y := by
    by_contra! h
    exact hc.not_ge (hsprod.trans (mul_nonpos_of_nonneg_of_nonpos hs.le h))
  let r := c / d y
  have hr : 0 < r := div_pos hc hy
  have hrs : r ≤ s := (div_le_iff₀ hy).2 hsprod
  have hrprod : r * d y = c := div_mul_cancel₀ _ hy.ne'
  refine ⟨y, y.2, r, hr, hrprod, ?_⟩
  intro z hz
  let T := S ∩ closedBall (y : ℂ) r
  have hyT : (y : ℂ) ∈ T := ⟨y.2, mem_closedBall_self hr.le⟩
  have hder (w : ℂ) (hw : w ∈ T) :
      HasFDerivWithinAt f (fderivWithin ℝ f S w) T w :=
    ((hf.differentiableOn_one w hw.1).hasFDerivWithinAt).mono inter_subset_left
  have hbd (w : ℂ) (hw : w ∈ T) : ‖fderivWithin ℝ f S w‖ ≤ 2 * d y :=
    hbound ⟨w, hw.1⟩ (by
      rw [Subtype.dist_eq, dist_comm]
      exact (mem_closedBall.mp hw.2).trans hrs)
  calc
    dist (f z) (f y) = ‖f z - f y‖ := dist_eq_norm _ _
    _ ≤ (2 * d y) * ‖z - (y : ℂ)‖ :=
      (hconv.inter (convex_closedBall _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hder hbd hyT hz
    _ ≤ (2 * d y) * r := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using mem_closedBall.mp hz.2) (by positivity)
    _ = 2 * c := by rw [mul_assoc, mul_comm (d y) r, hrprod]

private theorem exists_eventually_uniform_chart_patches
    {M W : Type*} [TopologicalSpace M] [MetricSpace W]
    {e : M → W} (he : IsEmbedding e) {S : Set M} (hS : IsCompact S)
    {ι : Type*} {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hcover : S ⊆ ⋃ i, U i) {δ C : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hC : ∀ i, 0 < C i)
    {Q : ι → OnePoint ℕ → Prop} (hQ : ∀ i, ∀ᶠ p in 𝓝 OnePoint.infty, Q i p) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ x ∈ S,
      ∃ i, e ⁻¹' ball (e x) η ⊆ U i ∧ d ≤ δ i ∧ C i ≤ B ∧ Q i p := by
  classical
  choose V hV hVU using fun i ↦ he.isInducing.isOpen_iff.mp (hU i)
  have hcover' : e '' S ⊆ ⋃ i, V i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, show x ∈ e ⁻¹' V i from (hVU i).symm ▸ hi⟩
  have hK := hS.image he.continuous
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcover'
  have ht' : e '' S ⊆ ⋃ i : t, V i := fun x hx ↦ by simpa only [iUnion_subtype] using ht hx
  obtain ⟨η, hη, hLeb⟩ := lebesgue_number_lemma_of_metric hK (fun i : t ↦ hV i) ht'
  let d := (1 + ∑ i ∈ t, (δ i)⁻¹)⁻¹
  let B := 1 + ∑ i ∈ t, C i
  have hsum : 0 ≤ ∑ i ∈ t, (δ i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hδ i)).le
  have hsum' : 0 ≤ ∑ i ∈ t, C i := Finset.sum_nonneg fun i _ ↦ (hC i).le
  have hev := (t.eventually_all).2 (fun i _ ↦ hQ i)
  refine ⟨η, hη, d, by dsimp [d]; positivity, B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hev] with p hp
  intro x hx
  obtain ⟨i, hi⟩ := hLeb (e x) (mem_image_of_mem e hx)
  refine ⟨i, fun y hy ↦ hVU i ▸ (show y ∈ e ⁻¹' V i from hi hy), ?_, ?_, hp i i.property⟩
  · have h : (δ i)⁻¹ ≤ ∑ j ∈ t, (δ j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (hδ j)).le) i.property
    calc
      d ≤ ((δ i)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr (hδ i)) (h.trans (by linarith))
      _ = δ i := inv_inv _
  · have h : C i ≤ ∑ j ∈ t, C j :=
      Finset.single_le_sum (fun j _ ↦ (hC j).le) i.property
    dsimp [B]
    linarith

section Global

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {Js : OnePoint ℕ → SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem areaDensity_nonneg {S : Set ℂ} {u : ℂ → M} {z : ℂ}
    (hJ : form.Tames J)
    (hCR : mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    0 ≤ boundaryAreaDensity form u S z := by
  rw [boundaryAreaDensity, hCR]
  by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ h).le

omit [T2Space M] in
private theorem exists_uniform_interior_estimate (hJ : ∀ p, form.Tames (Js p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R →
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
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨η, hη, d, hd, B₀, hB₀, hev⟩ :=
    exists_eventually_uniform_chart_patches hemb isCompact_univ hU hcover hδ hB hmv
  refine ⟨η, hη, d, hd, B₀, hB₀, ?_⟩
  filter_upwards [hev] with p hp
  intro u z r R hr hrR hu hcr hmap hint hsmall
  obtain ⟨x, hx, hdδ, hBB, hloc⟩ := hp (u z) (mem_univ _)
  refine (hloc hr hrR hu (hmap.mono_right hx) hcr hint (hsmall.trans_le hdδ)).trans
    (mul_le_mul_of_nonneg_right hBB (setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_))
  exact areaDensity_nonneg (S := univ) (u := u) (z := w) (hJ p)
    (by simpa only [mfderivWithin_univ] using hcr w (ball_subset_ball hrR.le hw))

section Boundary

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {i : N → M} {hω : form.IsNondegenerate}

omit [T2Space M] [CompactSpace M] in
private theorem exists_uniform_boundary_estimate (hJ : ∀ p, form.Tames (Js p))
    (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u : ℂ → M⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ w ∈ boundaryHalfPlane ∩ ball x R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
          Js p (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w, w.im = 0 → u w ∈ range i) →
      MapsTo u (boundaryHalfPlane ∩ ball x R) (e ⁻¹' ball (e (u x)) η) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) (boundaryHalfPlane ∩ ball x r) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < d →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  choose U hU hxU δ hδ B hB hmv using fun x : N ↦
    exists_eventually_uniform_boundary_area_estimate he hJ hL x (hconv (i x))
  have hcover : range i ⊆ ⋃ x, U x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨η, hη, d, hd, B₀, hB₀, hev⟩ := exists_eventually_uniform_chart_patches hemb
    (isCompact_range hL.isImmersion.contMDiff.continuous) hU hcover hδ hB hmv
  refine ⟨η, hη, d, hd, B₀, hB₀, ?_⟩
  filter_upwards [hev] with p hp
  intro u x z r R ρ hx hz hρ hrR hballs hu hcr huL hmap hInt hsmall
  obtain ⟨y, hy, hdδ, hBB, hloc⟩ := hp _ (huL x hx)
  refine (hloc hx hz hρ hrR hballs hu (hmap.mono_right hy) hcr
    (fun w _ hw ↦ huL w hw) hInt (hsmall.trans_le hdδ)).trans
    (mul_le_mul_of_nonneg_right hBB ?_)
  exact setIntegral_nonneg
    ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball)
    (fun w hw ↦ areaDensity_nonneg (hJ p) (hcr w ⟨hw.1, ball_subset_ball hrR.le hw.2⟩))

end Boundary

/-- A convergent tame family has a common positive area gap on a tail for nonconstant
entire pseudoholomorphic planes of finite symplectic area. -/
theorem exists_eventually_pos_plane_area_gap (hJ : ∀ p, form.Tames (Js p))
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = Js p (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      Integrable (boundaryAreaDensity form u univ) →
      (¬ ∃ x, EqOn u (fun _ ↦ x) univ) →
      ε ≤ ∫ z, boundaryAreaDensity form u univ z := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨η, hη, d, hd, B, hB, hmv⟩ := exists_uniform_interior_estimate hJ hconv hemb.isEmbedding he
  let c := η / 4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min d ((c / 2) ^ 2 / B), lt_min hd (by positivity), ?_⟩
  filter_upwards [hmv] with p hmv
  intro u hu hCR hInt hnc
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
  have hloc := hmv (half_pos hr) (by linarith : r / 2 < r) hu.contMDiffOn
    (fun z _ ↦ hCR z) huU hint hsmall'
  have hloc' : (c / 2) ^ 2 ≤ B * ∫ z, a z := calc
    (c / 2) ^ 2 = (r / 2) ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by rw [← hyr]; ring
    _ ≤ B * ∫ z in ball y (r / 2), a z := hloc
    _ ≤ B * ∫ z, a z := mul_le_mul_of_nonneg_left hmono hB.le
  exact (not_le_of_gt (lt_of_lt_of_le hsmall (min_le_right _ _)))
    ((div_le_iff₀ hB).2 (by simpa only [mul_comm B] using hloc'))

section Boundary

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {i : N → M} {hω : form.IsNondegenerate}

/-- For a convergent tame family, a common positive area gap holds on a tail for nonconstant
finite-area half-plane curves with boundary on the compact embedded Lagrangian. -/
theorem exists_eventually_pos_halfPlane_area_gap (hJ : ∀ p, form.Tames (Js p))
    (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ x z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (Js p).inChart x) ((Js OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 OnePoint.infty, ∀ ⦃u : ℂ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u boundaryHalfPlane →
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          Js p (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      (∀ z, z.im = 0 → u z ∈ range i) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane →
      (¬ ∃ x, EqOn u (fun _ ↦ x) boundaryHalfPlane) →
      ε ≤ ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨η₁, hη₁, d₁, hd₁, B₁, hB₁, hmv₁⟩ :=
    exists_uniform_interior_estimate hJ hconv hemb.isEmbedding he
  obtain ⟨η₂, hη₂, d₂, hd₂, B₂, hB₂, hmv₂⟩ :=
    exists_uniform_boundary_estimate hJ hL hconv hemb.isEmbedding he
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  let ε := min (min d₁ d₂) ((c / 8) ^ 2 / B)
  refine ⟨ε, lt_min (lt_min hd₁ hd₂) (by positivity), ?_⟩
  filter_upwards [hmv₁, hmv₂] with p hmv₁ hmv₂
  intro u hu hCR huL hInt hnc
  let H₀ := boundaryHalfPlane
  let f := e ∘ u
  let a := boundaryAreaDensity form u H₀
  let A₀ := ∫ z in H₀, a z
  have hf : ContDiffOn ℝ 1 f H₀ :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn (hu.of_le (by norm_num)))
  have hH : IsClosed H₀ := isClosed_le continuous_const Complex.continuous_im
  have huniq : UniqueDiffOn ℝ H₀ := uniqueDiffOn_setOfPred_le_im 0
  have hn : ¬ ∃ x, EqOn f (fun _ ↦ x) H₀ := by
    rintro ⟨x, hx⟩
    exact hnc ⟨u 0, fun z hz ↦ hemb.injective ((hx hz).trans (hx (by simp [H₀,
      boundaryHalfPlane])).symm)⟩
  obtain ⟨y, hy, r, hr, hyr, hclose⟩ := exists_firstExit_scale hH (convex_halfSpace_im_ge 0)
    huniq hf hn hc
  have ha (z : ℂ) (hz : z ∈ H₀) : 0 ≤ a z := areaDensity_nonneg (hJ p) (hCR z hz)
  have hmono {Q : Set ℂ} (hQ : Q ⊆ H₀) : ∫ z in Q, a z ≤ A₀ :=
    setIntegral_mono_set hInt (ae_restrict_of_forall_mem hH.measurableSet ha)
      (Eventually.of_forall hQ)
  by_contra! hsmall
  have hsmall₁ : A₀ < d₁ := hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsmall₂ : A₀ < d₂ := hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hmain : (r / 8) ^ 2 * ‖fderivWithin ℝ f H₀ y‖ ^ 2 ≤ B * A₀ := by
    by_cases hy₁ : r / 4 ≤ y.im
    · let R := r / 4
      let ρ := r / 8
      have hpos (z : ℂ) (hz : z ∈ ball y R) : 0 < z.im := by
        have h₁ := Complex.abs_im_le_norm (z - y)
        rw [Complex.sub_im, ← dist_eq_norm] at h₁
        have h₂ := (abs_le.mp h₁).1
        have h₃ := mem_ball.mp hz
        dsimp [R] at h₃
        linarith
      have hRH : ball y R ⊆ H₀ := fun z hz ↦ (hpos z hz).le
      have hρR : ρ < R := by dsimp [ρ, R]; linarith
      have hρH : ball y ρ ⊆ H₀ := (ball_subset_ball hρR.le).trans hRH
      have hnh (z : ℂ) (hz : z ∈ ball y R) : H₀ ∈ 𝓝 z :=
        mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hpos z hz))
          (fun _ hw ↦ hw.le)
      have hd (z : ℂ) (hz : z ∈ ball y R) :
          boundaryAreaDensity form u univ z = a z := by
        change boundaryAreaDensity form u univ z = boundaryAreaDensity form u H₀ z
        simp only [boundaryAreaDensity, mfderivWithin_univ, mfderivWithin_of_mem_nhds (hnh z hz)]
      have heq := setIntegral_congr_fun (μ := volume) measurableSet_ball
        (fun z hz ↦ hd z (ball_subset_ball hρR.le hz))
      have hi : IntegrableOn (boundaryAreaDensity form u univ) (ball y ρ) :=
        (hInt.mono_set hρH).congr_fun (fun z hz ↦ (hd z (ball_subset_ball hρR.le hz)).symm)
          measurableSet_ball
      have hηu : MapsTo u (ball y R) (e ⁻¹' ball (e (u y)) η₁) := fun z hz ↦ by
        change dist (f z) (f y) < η₁
        have hη : 2 * c < η₁ := by
          dsimp [c]
          linarith [min_le_left η₁ η₂]
        exact (hclose z ⟨hRH hz, ball_subset_closedBall
          (ball_subset_ball (by dsimp [R]; linarith : R ≤ r) hz)⟩).trans_lt hη
      have hmv := hmv₁ (by dsimp [ρ]; positivity : 0 < ρ) hρR (hu.mono hRH)
        (fun z hz ↦ by
          have h := hCR z (hRH hz)
          rw [mfderivWithin_of_mem_nhds (hnh z hz)] at h
          exact h)
        hηu hi (by rw [heq]; exact (hmono hρH).trans_lt hsmall₁)
      rw [heq] at hmv
      rw [fderivWithin_of_mem_nhds (hnh y (mem_ball_self (by dsimp [R]; positivity)))]
      exact hmv.trans (mul_le_mul (le_max_left _ _) (hmono hρH)
        (setIntegral_nonneg measurableSet_ball fun z hz ↦ ha z (hρH hz)) hB.le)
    · let x : ℂ := y.re
      let R := 3 * r / 4
      let s := r / 2
      let ρ := r / 4
      have hx : x.im = 0 := Complex.ofReal_im _
      have hxy : dist y x = y.im := by
        have heq : y - x = (y.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [x]
        rw [dist_eq_norm, heq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ y.im from hy)]
      have hxHy : x ∈ H₀ ∩ closedBall y r := ⟨hx.ge, mem_closedBall.2 (by
        rw [dist_comm, hxy]; linarith [lt_of_not_ge hy₁])⟩
      have hreg : H₀ ∩ ball x R ⊆ H₀ ∩ closedBall y r := fun z hz ↦
        ⟨hz.1, mem_closedBall.2 (by
          have hd := dist_triangle z x y
          rw [dist_comm x y, hxy] at hd
          have hh := mem_ball.mp hz.2
          dsimp [R] at hh
          linarith [lt_of_not_ge hy₁])⟩
      have hballs : ball y ρ ⊆ ball x s := ball_subset_ball' (by
        rw [hxy]
        dsimp [ρ, s]
        linarith [lt_of_not_ge hy₁])
      have hηu : MapsTo u (H₀ ∩ ball x R) (e ⁻¹' ball (e (u x)) η₂) := fun z hz ↦ by
        change dist (f z) (f x) < η₂
        have hη : 4 * c < η₂ := by dsimp [c]; linarith [min_le_right η₁ η₂]
        calc
          dist (f z) (f x) ≤ dist (f z) (f y) + dist (f y) (f x) := dist_triangle _ _ _
          _ ≤ 2 * c + 2 * c :=
            add_le_add (hclose z (hreg hz)) (by rw [dist_comm]; exact hclose x hxHy)
          _ < η₂ := by linarith
      have hsR : s < R := by dsimp [s, R]; linarith
      have hmv := hmv₂ hx hy (by dsimp [ρ]; positivity : 0 < ρ) hsR hballs
        (hu.mono inter_subset_left) (fun z hz ↦ hCR z hz.1) huL hηu
        (hInt.mono_set inter_subset_left)
        ((hmono (Q := H₀ ∩ ball x s) inter_subset_left).trans_lt hsmall₂)
      calc
        _ ≤ ρ ^ 2 * ‖fderivWithin ℝ f H₀ y‖ ^ 2 := by dsimp [ρ]; gcongr; linarith
        _ ≤ B₂ * ∫ z in H₀ ∩ ball x s, a z := hmv
        _ ≤ B * A₀ := mul_le_mul (le_max_right _ _) (hmono inter_subset_left)
          (setIntegral_nonneg (hH.measurableSet.inter measurableSet_ball)
            fun z hz ↦ ha z hz.1) hB.le
  have hge : (c / 8) ^ 2 / B ≤ A₀ := (div_le_iff₀ hB).2 (by
    rw [← hyr, mul_comm A₀]
    convert hmain using 1; ring)
  exact (not_le_of_gt (hsmall.trans_le (min_le_right _ _))) hge

end Boundary

end Global

end JainFirst
