module

public import JainFirst.LagrangianBoundaryEnergy
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Hofer
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# First-exit scales for holomorphic curves

Hofer's lemma selects a point and scale at which the product of the scale and the
derivative has a prescribed size. On that source ball the curve moves by at most twice
that size, so the mean-value estimate can be applied in one target chart.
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

section Charts

variable {E H M V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem exists_chartBall
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {p : M} (hp : p ∈ ψ.source) :
    ∃ (U : Set M) (K : Set V), IsOpen U ∧ p ∈ U ∧ U ⊆ ψ.source ∧ IsCompact K ∧
      K ⊆ ψ.target ∧ MapsTo ψ U K := by
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp ψ.open_target _ (ψ.map_source hp)
  refine ⟨ψ.source ∩ ψ ⁻¹' ball (ψ p) (r / 2), closedBall (ψ p) (r / 2),
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball,
    ⟨hp, mem_ball_self (half_pos hr)⟩, inter_subset_left, isCompact_closedBall _ _,
    (closedBall_subset_ball (by linarith)).trans hrK,
    fun y hy ↦ ball_subset_closedBall hy.2⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
private theorem exists_norm_fderivWithin_comp_le
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {K : Set V}
    (hK : IsCompact K) (hKψ : K ⊆ ψ.target)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ A > 0, ∀ ⦃u : ℂ → M⦄ ⦃S : Set ℂ⦄, UniqueDiffOn ℝ S →
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 u S → MapsTo u S ψ.source →
      ∀ z ∈ S, ψ (u z) ∈ K →
        ‖fderivWithin ℝ (e ∘ u) S z‖ ≤ A * ‖fderivWithin ℝ (ψ ∘ u) S z‖ := by
  have he' : ContDiffOn ℝ ∞ (e ∘ ψ.symm) ψ.target :=
    contMDiffOn_iff_contDiffOn.mp (he.comp_contMDiffOn ψ.symm.contMDiffOn)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((he'.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).mono hKψ)
  refine ⟨|B| + 1, by positivity, fun u S hS hu huψ z hz hzK ↦ ?_⟩
  have hg : DifferentiableWithinAt ℝ (ψ ∘ u) S z :=
    (contMDiffOn_iff_contDiffOn.mp ((ψ.contMDiffOn.of_le (by simp)).comp hu huψ)
      z hz).differentiableWithinAt one_ne_zero
  have heq : EqOn ((e ∘ ψ.symm) ∘ (ψ ∘ u)) (e ∘ u) S :=
    fun w hw ↦ congrArg e (ψ.left_inv (huψ hw))
  have hc := (he'.contDiffAt (ψ.open_target.mem_nhds (hKψ hzK))).differentiableAt (by simp)
  rw [← fderivWithin_congr heq (heq hz), fderivWithin_comp z hc.differentiableWithinAt hg
    (mapsTo_univ _ _) (hS z hz), fderivWithin_univ]
  exact ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
    (mul_le_mul_of_nonneg_right ((hB _ hzK).trans (by linarith [le_abs_self B]))
      (norm_nonneg _))

private theorem exists_chart_interior_energy_estimate {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {K : Set V}
    (hK : IsCompact K) (hKψ : K ⊆ ψ.target)
    {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) → MapsTo u (ball z R) ψ.source →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        J (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      MapsTo (ψ ∘ u) (ball z r) K →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      ∫ w in ball z r, boundaryAreaDensity form u univ w < δ →
      r ^ 2 * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤
        C * ∫ w in ball z r, boundaryAreaDensity form u univ w := by
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hJsq (x : V) (hx : x ∈ K) (v : V) : J' x (J' x v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKψ hx) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKψ hx)))
        (ψ.symm.mdifferentiableAt (by simp) (hKψ hx)) v
  obtain ⟨d, hd, hmv⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball
      ψ.open_target (hJ'.of_le (by simp)) hK hKψ hJsq
  obtain ⟨A, hA, hcomp⟩ := exists_norm_fderivWithin_comp_le ψ hK hKψ he
  obtain ⟨a, _, ha, _, hcmp⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKψ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKψ)
  let C := (A * (1 + |B|)) ^ 2 * (8 / a / Real.pi)
  refine ⟨a * d, mul_pos ha hd, C, by dsimp [C]; positivity, ?_⟩
  intro u z r R hr hrR hu hmaps hcr huK hInt hE
  let g := ψ ∘ u
  let E := ∫ w in ball z r, boundaryAreaDensity form u univ w
  let Q := ∫ w in ball z r, ‖fderiv ℝ g w 1‖ ^ 2
  have hz : z ∈ ball z r := mem_ball_self hr
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR.le
  have hclosed : closedBall z r ⊆ ball z R := closedBall_subset_ball hrR
  have hh (w : ℂ) (hw : w ∈ ball z R) :
      mfderivWithin 𝓘(ℝ, ℂ) I u (ball z R) w = mfderiv 𝓘(ℝ, ℂ) I u w :=
    mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)
  obtain ⟨hg, htr⟩ := lagrangianBoundaryChart_transport form J ψ isOpen_ball.uniqueDiffOn
    hu hmaps (fun w hw ↦ by rw [hh w hw]; exact hcr w hw)
  have htr' (w : ℂ) (hw : w ∈ ball z R) :
      fderiv ℝ g w Complex.I = J' (g w) (fderiv ℝ g w 1) ∧
      boundaryAreaDensity form u univ w =
        boundaryChartForm form ψ (g w) ![fderiv ℝ g w 1, fderiv ℝ g w Complex.I] := by
    have h := htr w hw
    rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)] at h
    exact ⟨h.1, by
      simpa only [g, Function.comp_apply, boundaryAreaDensity, hh w hw, mfderivWithin_univ]
        using h.2⟩
  have hcont := (hg.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))
    |>.clm_apply (continuousOn_const (c := (1 : ℂ))) |>.mono hclosed
  have hQint : IntegrableOn (fun w ↦ ‖fderiv ℝ g w 1‖ ^ 2) (ball z r) :=
    (hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall z r)
      |>.mono_set ball_subset_closedBall
  have hAQ : a * Q ≤ E := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQint.const_mul a) hInt measurableSet_ball fun w hw ↦ by
      obtain ⟨hc, he⟩ := htr' w (hsub hw)
      rw [he, hc]
      exact (hcmp _ (huK hw) _).1
  have hmv' := hmv hr.le (hg.mono hsub) hcont
    (fun w hw ↦ (htr' w (hsub hw)).1) huK
    (lt_of_mul_lt_mul_left (hAQ.trans_lt hE) ha.le)
  have hsq : r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2 ≤ (8 / a / Real.pi) * E := by
    have hq : Q ≤ E / a := (le_div_iff₀ ha).2 (by linarith only [hAQ])
    have hp : 0 < Real.pi := Real.pi_pos
    calc
      _ = (Real.pi * r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2) / Real.pi := by field_simp
      _ ≤ (8 * Q) / Real.pi := div_le_div_of_nonneg_right hmv' hp.le
      _ ≤ (8 * (E / a)) / Real.pi :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num)) hp.le
      _ = _ := by ring
  have hf := hcomp isOpen_ball.uniqueDiffOn (hu.of_le (by norm_num)) hmaps z (hsub hz) (huK hz)
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hsub hz)),
    fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hsub hz))] at hf
  have hop := (fderiv ℝ g z).norm_le_of_apply_I_eq (htr' z (hsub hz)).1
    ((hB _ (huK hz)).trans (le_abs_self B)) le_rfl
  have htotal : ‖fderiv ℝ (e ∘ u) z‖ ≤ A * (1 + |B|) * ‖fderiv ℝ g z 1‖ := by
    simpa only [mul_assoc] using hf.trans (mul_le_mul_of_nonneg_left hop hA.le)
  calc
    _ ≤ r ^ 2 * (A * (1 + |B|) * ‖fderiv ℝ g z 1‖) ^ 2 := by gcongr
    _ = (A * (1 + |B|)) ^ 2 * (r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2) := by ring
    _ ≤ C * E := by
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

end Charts

private theorem exists_uniform_chart_patches {M W : Type*} [TopologicalSpace M] [MetricSpace W]
    {e : M → W} (he : IsEmbedding e) {S : Set M} (hS : IsCompact S)
    {ι : Type*} {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hcover : S ⊆ ⋃ i, U i) {δ C : ι → ℝ} (hδ : ∀ i, 0 < δ i) (hC : ∀ i, 0 < C i) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ x ∈ S,
      ∃ i, e ⁻¹' ball (e x) η ⊆ U i ∧ d ≤ δ i ∧ C i ≤ B := by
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
  refine ⟨η, hη, d, by dsimp [d]; positivity, B, by dsimp [B]; positivity, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hLeb (e x) (mem_image_of_mem e hx)
  refine ⟨i, fun y hy ↦ hVU i ▸ (show y ∈ e ⁻¹' V i from hi hy), ?_, ?_⟩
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
private theorem exists_uniform_interior_estimate (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        J (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      MapsTo u (ball z R) (e ⁻¹' ball (e (u z)) η) →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      (∫ w in ball z r, boundaryAreaDensity form u univ w) < d →
      r ^ 2 * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤
        B * ∫ w in ball z r, boundaryAreaDensity form u univ w := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V, finrank_euclideanSpace])
  let ψ (p : M) : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞ :=
    (extChartPartialDiffeomorph I ∞ p).trans (A.toPartialDiffeomorph)
  have hψ (p : M) : p ∈ (ψ p).source := by
    rw [show ψ p = _ from rfl, PartialDiffeomorph.trans_source]
    refine ⟨(mem_extChartPartialDiffeomorph_source I ∞ p).2
      BoundarylessManifold.isInteriorPoint, ?_⟩
    change _ ∈ A.toPartialDiffeomorph.toPartialEquiv.source
    rw [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
    exact mem_univ _
  choose U K hU hpU hUψ hK hKψ hUK using fun p : M ↦ exists_chartBall (ψ p) (hψ p)
  choose δ hδ C hC hmv using
    fun p : M ↦ exists_chart_interior_energy_estimate hJ (ψ p) (hK p) (hKψ p) he
  have hcover : (univ : Set M) ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ :=
    exists_uniform_chart_patches hemb isCompact_univ hU hcover hδ hC
  refine ⟨η, hη, d, hd, B, hB, fun u z r R hr hrR hu hc huη hi hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb (u z) (mem_univ _)
  have huU : MapsTo u (ball z R) (U p) := huη.mono_right hp
  have hloc := hmv p hr hrR hu (huU.mono_right (hUψ p)) hc
    (fun w hw ↦ hUK p (huU (ball_subset_ball hrR.le hw))) hi (hsmall.trans_le hdδ)
  refine hloc.trans (mul_le_mul_of_nonneg_right hCB ?_)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ areaDensity_nonneg hJ ?_
  simpa only [mfderivWithin_univ] using hc w (ball_subset_ball hrR.le hw)

/-- A compact tame target has a positive area gap for nonconstant entire pseudoholomorphic
planes of finite symplectic area. The target needs a smooth two-form taming the structure. -/
theorem exists_pos_plane_area_gap (hJ : form.Tames J) :
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄, ContMDiff 𝓘(ℝ, ℂ) I 3 u →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      Integrable (boundaryAreaDensity form u univ) →
      (¬ ∃ x, EqOn u (fun _ ↦ x) univ) →
      ε ≤ ∫ z, boundaryAreaDensity form u univ z := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨η, hη, d, hd, B, hB, hmv⟩ := exists_uniform_interior_estimate hJ hemb.isEmbedding he
  let c := η / 4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min d ((c / 2) ^ 2 / B), lt_min hd (by positivity), ?_⟩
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
  have ha (z : ℂ) : 0 ≤ a z := areaDensity_nonneg hJ (by simpa using hCR z)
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

/-- In the affine chart of the Riemann sphere, the same positive lower bound applies to the
symplectic area of a nonconstant sphere. Area is computed on that chart in complex coordinates. -/
theorem exists_pos_sphere_area_gap (hJ : form.Tames J) :
    ∃ ε > 0, ∀ ⦃u : OnePoint ℂ → M⦄, Continuous u →
      let v : ℂ → M := fun z ↦ u z
      ContMDiff 𝓘(ℝ, ℂ) I 3 v →
      (∀ z, mfderiv 𝓘(ℝ, ℂ) I v z Complex.I = J (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))) →
      Integrable (boundaryAreaDensity form v univ) →
      (¬ ∃ x, ∀ z, u z = x) →
      ε ≤ ∫ z, boundaryAreaDensity form v univ z := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_plane_area_gap hJ
  refine ⟨ε, hε, ?_⟩
  intro u hu v hv hc hi hn
  refine hgap hv hc hi ?_
  rintro ⟨x, hx⟩
  apply hn
  refine ⟨x, fun z ↦ ?_⟩
  have hd : DenseRange (fun w : ℂ ↦ (w : OnePoint ℂ)) := OnePoint.denseRange_coe
  exact hd.induction_on z (isClosed_singleton.preimage hu) fun w ↦ hx (mem_univ w)

section Boundary

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {i : N → M} {hω : form.IsNondegenerate}

omit [T2Space M] [CompactSpace M] in
private theorem exists_uniform_boundary_estimate (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ ⦃u : ℂ → M⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ w ∈ boundaryHalfPlane ∩ ball x R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
          J (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w, w.im = 0 → u w ∈ range i) →
      MapsTo u (boundaryHalfPlane ∩ ball x R) (e ⁻¹' ball (e (u x)) η) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < d →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  choose ψ hp hψ₀ hψL hψsmooth hstd using exists_lagrangianBoundaryChart hω hJ hL
  choose U K hU hpU hUψ hK hKψ hUK using fun p : N ↦ exists_chartBall (ψ p) (hp p)
  choose A hA hcomp using fun p : N ↦ exists_norm_fderivWithin_comp_le (ψ p) (hK p) (hKψ p) he
  have hmv (p : N) := exists_lagrangianBoundaryChart_meanValue hJ (ψ p) (hψL p) (hstd p)
    (hK p) (hKψ p)
  choose a b C δ ha hb hC hδ hmv using hmv
  let C' p := A p ^ 2 * C p / Real.pi
  have hC' p : 0 < C' p :=
    div_pos (mul_pos (sq_pos_of_pos (hA p)) (hC p)) Real.pi_pos
  have hcover : range i ⊆ ⋃ p, U p := by rintro _ ⟨p, rfl⟩; exact mem_iUnion.2 ⟨p, hpU p⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ := exists_uniform_chart_patches hemb
    (isCompact_range hL.isImmersion.contMDiff.continuous) hU hcover hδ hC'
  refine ⟨η, hη, d, hd, B, hB, fun u x z r R ρ hx hz hρ hrR hballs hu hc huL huη hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb _ (huL x hx)
  have huU := huη.mono_right hp
  have huψ := huU.mono_right (hUψ p)
  have hK' : MapsTo (ψ p ∘ u) (boundaryHalfPlane ∩ ball x r) (K p) :=
    fun w hw ↦ hUK p (huU ⟨hw.1, ball_subset_ball hrR.le hw.2⟩)
  let A₀ := ∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w
  have hmv' := (hmv p hx hz hρ hrR hballs hu huψ hc (fun w _ hw ↦ huL w hw) hK').2.2
    (hsmall.trans_le hdδ) |>.2
  have hz' : z ∈ ball x r := hballs (mem_ball_self hρ)
  have hzR : z ∈ ball x R := ball_subset_ball hrR.le hz'
  have huniq : UniqueDiffOn ℝ (boundaryHalfPlane ∩ ball x R) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have h := hcomp p huniq (hu.of_le (by norm_num)) huψ z ⟨hz, hzR⟩ (hK' ⟨hz, hz'⟩)
  rw [fderivWithin_inter (isOpen_ball.mem_nhds hzR),
    fderivWithin_inter (isOpen_ball.mem_nhds hzR)] at h
  have hπ : 0 < Real.pi := Real.pi_pos
  have h0 : 0 ≤ A₀ := setIntegral_nonneg
    ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball)
    (fun w hw ↦ areaDensity_nonneg hJ (hc w ⟨hw.1, ball_subset_ball hrR.le hw.2⟩))
  calc
    _ ≤ ρ ^ 2 * (A p * ‖fderivWithin ℝ (ψ p ∘ u) boundaryHalfPlane z‖) ^ 2 := by gcongr
    _ = A p ^ 2 * (Real.pi * ρ ^ 2 * ‖fderivWithin ℝ (ψ p ∘ u) boundaryHalfPlane z‖ ^ 2) /
        Real.pi := by field_simp
    _ ≤ A p ^ 2 * (C p * A₀) / Real.pi := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmv' (sq_nonneg _)) hπ.le
    _ = C' p * A₀ := by dsimp [C']; ring
    _ ≤ B * A₀ := mul_le_mul_of_nonneg_right hCB h0

/-- A compact tame target and a compact embedded Lagrangian have a uniform positive area
gap for nonconstant finite-area half-plane curves with boundary on the Lagrangian. -/
theorem exists_pos_halfPlane_area_gap (hJ : form.Tames J) (hL : hω.IsLagrangianEmbedding I' i) :
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u boundaryHalfPlane →
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      (∀ z, z.im = 0 → u z ∈ range i) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane →
      (¬ ∃ x, EqOn u (fun _ ↦ x) boundaryHalfPlane) →
      ε ≤ ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨η₁, hη₁, d₁, hd₁, B₁, hB₁, hmv₁⟩ :=
    exists_uniform_interior_estimate hJ hemb.isEmbedding he
  obtain ⟨η₂, hη₂, d₂, hd₂, B₂, hB₂, hmv₂⟩ :=
    exists_uniform_boundary_estimate hJ hL hemb.isEmbedding he
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  let ε := min (min d₁ d₂) ((c / 8) ^ 2 / B)
  refine ⟨ε, lt_min (lt_min hd₁ hd₂) (by positivity), fun u hu hCR huL hInt hnc ↦ ?_⟩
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
  have ha (z : ℂ) (hz : z ∈ H₀) : 0 ≤ a z := areaDensity_nonneg hJ (hCR z hz)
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
