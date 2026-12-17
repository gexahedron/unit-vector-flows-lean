module

public import JainFirst.LagrangianBoundaryEnergy
import JainFirst.CompactnessG3cBoundaryRemoval
import JainFirst.CompactnessG3cHalfAnnulus
import Mathlib.Analysis.Complex.Convex
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# Small-energy gradient bounds near a boundary puncture

A weighted derivative maximum on a closed source ball selects a scale on which the image
lies in one of the compact target patches. The scale is capped by the target chart size
and recovered by the small-energy mean-value estimate. The derivative of the curve in a
smooth Euclidean embedding is therefore controlled by the energy even when the entire
punctured half-disc involves several target charts.

The local estimates use the same chart argument as `HolomorphicEnergyGap`.
-/

public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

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

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The area density of a smooth half-disc solution is continuous up to its real edge. -/
theorem continuousOn_boundaryAreaDensity_of_punctured_map
    {u : ℂ → M} {O : Set ℂ} (hO : IsOpen O)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ O))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ O,
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) :
    ContinuousOn (boundaryAreaDensity form u boundaryHalfPlane) (boundaryHalfPlane ∩ O) := by
  intro z hz
  let ψ := extChartPartialDiffeomorph I ∞ (u z)
  have hx : u z ∈ ψ.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ (u z)).2 BoundarylessManifold.isInteriorPoint
  have hnear : ∀ᶠ w in 𝓝[boundaryHalfPlane ∩ O] z, u w ∈ ψ.source :=
    (hu.continuousOn z hz).tendsto.eventually (ψ.open_source.mem_nhds hx)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨V, hVmap, hV, hzV⟩ := _root_.eventually_nhds_iff.1 hnear
  let O' := O ∩ V
  let S := boundaryHalfPlane ∩ O'
  have hO' : IsOpen O' := hO.inter hV
  have hzS : z ∈ S := ⟨hz.1, hz.2, hzV⟩
  have hsub : S ⊆ boundaryHalfPlane ∩ O :=
    fun _ hw ↦ ⟨hw.1, hw.2.1⟩
  have hmaps : MapsTo u S ψ.source :=
    fun w hw ↦ hVmap w hw.2.2 (hsub hw)
  have hdiff : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO'
  have hd (w : ℂ) (hw : w ∈ S) :
      mfderivWithin 𝓘(ℝ, ℂ) I u S w = mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w :=
    mfderivWithin_inter (hO'.mem_nhds hw.2)
  obtain ⟨hf, htr⟩ := lagrangianBoundaryChart_transport form J ψ hdiff (hu.mono hsub) hmaps
    (fun w hw ↦ by rw [hd w hw]; exact hCR w (hsub hw))
  let D := fderivWithin ℝ (ψ ∘ u) S
  have hD : ContinuousOn D S := hf.continuousOn_fderivWithin hdiff (by norm_num)
  let g (w : ℂ) := boundaryChartForm form ψ (ψ (u w)) ![D w 1, D w Complex.I]
  have hg : ContinuousOn g S := by
    have hform := (contDiffOn_boundaryChartForm form ψ).continuousOn.comp hf.continuousOn
      (fun w hw ↦ ψ.map_source (hmaps hw) : MapsTo (ψ ∘ u) S ψ.target)
    refine hform.eval (continuousOn_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact hD.clm_apply continuousOn_const
    · exact hD.clm_apply continuousOn_const
  have heq : EqOn (boundaryAreaDensity form u boundaryHalfPlane) g S := by
    intro w hw
    have hEq : boundaryAreaDensity form u S w =
        boundaryAreaDensity form u boundaryHalfPlane w := by
      simp only [boundaryAreaDensity, hd w hw]
    rw [← hEq]
    exact (htr w hw).2
  have hcont := (hg.congr heq) z hzS
  have hset : S = (boundaryHalfPlane ∩ O) ∩ V := (inter_assoc _ _ _).symm
  rw [hset, continuousWithinAt_inter (hV.mem_nhds hzV)] at hcont
  exact hcont

omit [T2Space M] in
/-- Tameness on a compact target bounds the squared Euclidean derivative of a
half-disc solution by its symplectic area density, pointwise and uniformly. -/
theorem exists_boundaryAmbient_deriv_sq_le_areaDensity (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ D > 0, ∀ ⦃u : ℂ → M⦄ ⦃O : Set ℂ⦄, IsOpen O →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ boundaryHalfPlane ∩ O,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      ∀ z ∈ boundaryHalfPlane ∩ O, ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        D * boundaryAreaDensity form u boundaryHalfPlane z := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V, finrank_euclideanSpace])
  let ψ (p : M) : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞ :=
    (extChartPartialDiffeomorph I ∞ p).trans A.toPartialDiffeomorph
  have hψ (p : M) : p ∈ (ψ p).source := by
    rw [show ψ p = _ from rfl, PartialDiffeomorph.trans_source]
    refine ⟨(mem_extChartPartialDiffeomorph_source I ∞ p).2
      BoundarylessManifold.isInteriorPoint, ?_⟩
    change _ ∈ A.toPartialDiffeomorph.toPartialEquiv.source
    rw [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
    exact mem_univ _
  choose U K hU hpU hUψ hK hKψ hUK using fun p : M ↦ exists_chartBall (ψ p) (hψ p)
  choose B hB hcomp using
    fun p : M ↦ exists_norm_fderivWithin_comp_le (ψ p) (hK p) (hKψ p) he
  choose a b ha hb hcmp using fun p : M ↦ exists_boundaryChart_energy_bounds hJ (ψ p)
    (hK p) (hKψ p)
  let J' (p : M) := J.chartPushforward (ψ p).toOpenPartialHomeomorph
  have hJ' (p : M) : ContDiffOn ℝ ∞ (J' p) (ψ p).target :=
    J.contDiffOn_chartPushforward (ψ p).contMDiffOn (ψ p).symm.contMDiffOn
  choose c hc using fun p : M ↦
    (hK p).exists_bound_of_continuousOn ((hJ' p).continuousOn.mono (hKψ p))
  let C (p : M) := (B p * (1 + |c p|)) ^ 2 / a p
  have hC (p : M) : 0 < C p := by
    have hBp := hB p
    exact div_pos (by positivity) (ha p)
  have hcover : (univ : Set M) ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, D, hD, hLeb⟩ :=
    exists_uniform_chart_patches hemb isCompact_univ hU hcover
      (δ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hC
  refine ⟨D, hD, fun u O hO hu hCR z hz ↦ ?_⟩
  obtain ⟨p, hp, -, hCD⟩ := hLeb (u z) (mem_univ _)
  have hzU : u z ∈ U p := hp (mem_ball_self hη)
  have hnear : ∀ᶠ w in 𝓝[boundaryHalfPlane ∩ O] z, u w ∈ U p :=
    (hu.continuousOn z hz).tendsto.eventually ((hU p).mem_nhds hzU)
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨V', hVmap, hV, hzV⟩ := _root_.eventually_nhds_iff.1 hnear
  let S := boundaryHalfPlane ∩ (O ∩ V')
  have hs : S ⊆ boundaryHalfPlane ∩ O := fun _ hw ↦ ⟨hw.1, hw.2.1⟩
  have hzS : z ∈ S := ⟨hz.1, hz.2, hzV⟩
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter (hO.inter hV)
  have hm : MapsTo u S (U p) := fun w hw ↦ hVmap w hw.2.2 (hs hw)
  have hmS := hm.mono_right (hUψ p)
  have hdeq (w : ℂ) (hw : w ∈ S) :
      mfderivWithin 𝓘(ℝ, ℂ) I u S w = mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w :=
    mfderivWithin_inter ((hO.inter hV).mem_nhds hw.2)
  obtain ⟨_, htr⟩ := lagrangianBoundaryChart_transport form J (ψ p) hS (hu.mono hs) hmS
    (fun w hw ↦ by rw [hdeq w hw]; exact hCR w (hs hw))
  let L := fderivWithin ℝ (ψ p ∘ u) S z
  have hzK := hUK p hzU
  have hop := L.norm_le_of_apply_I_eq (htr z hzS).1
    ((hc p _ hzK).trans (le_abs_self _)) le_rfl
  have harea : a p * ‖L 1‖ ^ 2 ≤ boundaryAreaDensity form u boundaryHalfPlane z := by
    rw [show boundaryAreaDensity form u boundaryHalfPlane z = boundaryAreaDensity form u S z
      by simp only [boundaryAreaDensity, hdeq z hzS], (htr z hzS).2, (htr z hzS).1]
    exact (hcmp p _ hzK _).1
  have hcomp' := hcomp p hS ((hu.mono hs).of_le (by norm_num)) hmS z hzS hzK
  rw [show fderivWithin ℝ (e ∘ u) S z = fderivWithin ℝ (e ∘ u) boundaryHalfPlane z from
    fderivWithin_inter ((hO.inter hV).mem_nhds hzS.2)] at hcomp'
  have hle : ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ≤ (B p * (1 + |c p|)) * ‖L 1‖ :=
    hcomp'.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hop (hB p).le)
  have hquot : ‖L 1‖ ^ 2 ≤ boundaryAreaDensity form u boundaryHalfPlane z / a p :=
    (le_div_iff₀ (ha p)).2 (by simpa only [mul_comm] using harea)
  calc
    _ ≤ ((B p * (1 + |c p|)) * ‖L 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ (B p * (1 + |c p|)) ^ 2 * (boundaryAreaDensity form u boundaryHalfPlane z / a p) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hquot (sq_nonneg _)
    _ = C p * boundaryAreaDensity form u boundaryHalfPlane z := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCD (areaDensity_nonneg hJ (hCR z hz))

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
      (∀ w ∈ ball x R, w.im = 0 → u w ∈ range i) →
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
  have hz' : z ∈ ball x r := hballs (mem_ball_self hρ)
  have hR : 0 < R := (nonempty_ball.mp ⟨z, hz'⟩).trans hrR
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb _ (huL x (mem_ball_self hR) hx)
  have huU := huη.mono_right hp
  have huψ := huU.mono_right (hUψ p)
  have hK' : MapsTo (ψ p ∘ u) (boundaryHalfPlane ∩ ball x r) (K p) :=
    fun w hw ↦ hUK p (huU ⟨hw.1, ball_subset_ball hrR.le hw.2⟩)
  let A₀ := ∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w
  have hmv' := (hmv p hx hz hρ hrR hballs hu huψ hc
    (fun w hb hw ↦ huL w (ball_subset_ball hrR.le hb) hw) hK').2.2
    (hsmall.trans_le hdδ) |>.2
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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M] [FiniteDimensional ℝ F] [I'.Boundaryless] [IsManifold I' ∞ N]
  [CompactSpace N] in
private theorem exists_weighted_derivative_scale
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O : Set ℂ} (hO : IsOpen O) {f : ℂ → W}
    (hf : ContDiffOn ℝ 1 f (boundaryHalfPlane ∩ O)) {z : ℂ} (hz : z ∈ boundaryHalfPlane)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hO' : boundaryHalfPlane ∩ closedBall z r ⊆ O)
    (hzpos : 0 < ‖fderivWithin ℝ f boundaryHalfPlane z‖) :
    ∃ y ∈ boundaryHalfPlane ∩ closedBall z r, ∃ s > 0,
      boundaryHalfPlane ∩ closedBall y s ⊆ boundaryHalfPlane ∩ closedBall z r ∧
      min (r / 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖) c ≤
        s * ‖fderivWithin ℝ f boundaryHalfPlane y‖ ∧
      ∀ w ∈ boundaryHalfPlane ∩ closedBall y s, dist (f w) (f y) ≤ 2 * c := by
  let K := boundaryHalfPlane ∩ closedBall z r
  let d (w : ℂ) := ‖fderivWithin ℝ f boundaryHalfPlane w‖
  let weight (w : ℂ) := (r - dist w z) * d w
  have hH : IsClosed boundaryHalfPlane := isClosed_le continuous_const Complex.continuous_im
  have hK : IsCompact K := (isCompact_closedBall z r).inter_left hH
  have hzK : z ∈ K := ⟨hz, mem_closedBall_self hr.le⟩
  have hdc : ContinuousOn d K := by
    have huniq : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
    have hD : ContinuousOn (fderivWithin ℝ f boundaryHalfPlane) (boundaryHalfPlane ∩ O) :=
      (hf.continuousOn_fderivWithin (huniq.inter hO) le_rfl).congr
        fun w hw ↦ (fderivWithin_inter (hO.mem_nhds hw.2)).symm
    have hs : K ⊆ boundaryHalfPlane ∩ O := fun w hw ↦ ⟨hw.1, hO' hw⟩
    exact (hD.mono hs).norm
  have hwc : ContinuousOn weight K :=
    (continuous_const.sub (continuous_id.dist continuous_const)).continuousOn.mul hdc
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ hwc
  let a := r - dist y z
  have hymax : r * d z ≤ a * d y := by
    simpa [a, weight] using (hmax hzK : weight z ≤ weight y)
  have hapos : 0 < a := by
    by_contra! h
    exact (mul_pos hr hzpos).not_ge (hymax.trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)))
  have hypos : 0 < d y := by
    by_contra! h
    exact (mul_pos hr hzpos).not_ge (hymax.trans (mul_nonpos_of_nonneg_of_nonpos hapos.le h))
  let s := min (a / 2) (c / d y)
  have hs : 0 < s := lt_min (half_pos hapos) (div_pos hc hypos)
  have hsa : s ≤ a / 2 := min_le_left _ _
  have hsc : s * d y ≤ c := (le_div_iff₀ hypos).1 (min_le_right _ _)
  let T := boundaryHalfPlane ∩ closedBall y s
  have hyT : y ∈ T := ⟨hy.1, mem_closedBall_self hs.le⟩
  have hK' (w : ℂ) (hw : w ∈ T) : dist w z ≤ s + dist y z :=
    (dist_triangle w y z).trans (add_le_add (mem_closedBall.mp hw.2) le_rfl)
  have hTK : T ⊆ K := fun w hw ↦ ⟨hw.1, mem_closedBall.2 (by
    have h := hK' w hw
    dsimp [a] at hsa hapos
    linarith)⟩
  have hbound (w : ℂ) (hw : w ∈ T) : d w ≤ 2 * d y := by
    have hweight : a / 2 ≤ r - dist w z := by
      have h := hK' w hw
      dsimp [a] at hsa ⊢
      linarith
    have hm : (a / 2) * d w ≤ a * d y :=
      (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (hmax (hTK hw))
    rw [show a * d y = (a / 2) * (2 * d y) by ring] at hm
    exact le_of_mul_le_mul_left hm (half_pos hapos)
  refine ⟨y, hy, s, hs, hTK, ?_, ?_⟩
  · rcases le_total (a / 2) (c / d y) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [show s = a / 2 from min_eq_left h]
      linarith only [hymax]
    · rw [show s = c / d y from min_eq_right h, div_mul_cancel₀ _ hypos.ne']
      exact min_le_right _ _
  · intro w hw
    have hD (v : ℂ) (hv : v ∈ T) :
        HasFDerivWithinAt f (fderivWithin ℝ f boundaryHalfPlane v) T v := by
      have ho := hO' (hTK hv)
      have hd := (hf.differentiableOn_one _ ⟨hv.1, ho⟩).hasFDerivWithinAt
      rw [fderivWithin_inter (hO.mem_nhds ho)] at hd
      exact hd.mono (fun q hq ↦ ⟨hq.1, hO' (hTK hq)⟩)
    have hconv : Convex ℝ T := (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)
    calc
      dist (f w) (f y) = ‖f w - f y‖ := dist_eq_norm _ _
      _ ≤ (2 * d y) * ‖w - y‖ :=
        hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hbound hyT hw
      _ ≤ (2 * d y) * s := mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using mem_closedBall.mp hw.2) (by positivity)
      _ ≤ 2 * c := by linarith only [hsc]

omit [T2Space M] in
/-- On a compact tame target with a compact Lagrangian boundary, a sufficiently small
area in a half-disc of radius twice the distance to the puncture bounds the square
of the full derivative, multiplied by the squared distance. The derivative is measured
in any fixed smooth Euclidean embedding of the target. -/
theorem exists_boundaryPuncture_ambient_gradient_bound (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → M⦄ ⦃x₀ : ℂ⦄ ⦃R : ℝ⦄,
      x₀.im = 0 →
      let O := ball x₀ R \ {x₀}
      let S := boundaryHalfPlane ∩ O
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S →
      (∀ w ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
        J (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w ∈ O, w.im = 0 → u w ∈ range i) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
        (boundaryHalfPlane ∩ ball x₀ R) →
      ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ (R / 2) \ {x₀}),
        let d := dist z x₀
        let area := ∫ w in boundaryHalfPlane ∩ ball x₀ (2 * d),
          boundaryAreaDensity form u boundaryHalfPlane w
        area < δ →
        d ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤ C * area := by
  obtain ⟨η₁, hη₁, d₁, hd₁, B₁, hB₁, hmv₁⟩ := exists_uniform_interior_estimate hJ hemb he
  obtain ⟨η₂, hη₂, d₂, hd₂, B₂, hB₂, hmv₂⟩ := exists_uniform_boundary_estimate hJ hL hemb he
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  let δ := min (min d₁ d₂) ((c / 8) ^ 2 / B)
  refine ⟨δ, lt_min (lt_min hd₁ hd₂) (by positivity), 1024 * B, by positivity, ?_⟩
  intro u x₀ R _ O S hu hCR huL hInt z hz d area hsmall
  let f := e ∘ u
  let a := boundaryAreaDensity form u boundaryHalfPlane
  let T := boundaryHalfPlane ∩ ball x₀ (2 * d)
  have hd : 0 < d := dist_pos.mpr hz.2.2
  have hdR : 2 * d < R := by have := mem_ball.mp hz.2.1; dsimp [d]; linarith
  have hT : T ⊆ boundaryHalfPlane ∩ ball x₀ R :=
    inter_subset_inter_right _ (ball_subset_ball hdR.le)
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hK : boundaryHalfPlane ∩ closedBall z (d / 2) ⊆ O := by
    intro w hw
    have h₁ := (mem_closedBall.mp hw.2 : dist w z ≤ d / 2)
    refine ⟨mem_ball.2 ?_, ?_⟩
    · have h₂ := dist_triangle w z x₀
      dsimp [d] at hdR h₁
      linarith
    · intro heq
      have hwx : w = x₀ := heq
      rw [hwx, dist_comm] at h₁
      change d ≤ d / 2 at h₁
      linarith
  have hf : ContDiffOn ℝ 1 f S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.of_le (by simp)).comp_contMDiffOn (hu.of_le (by norm_num)))
  have hS' : ∀ y ∈ T, y ≠ x₀ → y ∈ S := fun y hy hne ↦ ⟨hy.1, (hT hy).2, hne⟩
  have ha : 0 ≤ᵐ[volume.restrict T] a := by
    have hmeas : MeasurableSet T :=
      (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball
    filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae (volume.ae_ne x₀)] with y hy hne
    exact areaDensity_nonneg hJ (hCR y (hS' y hy hne))
  have hmono {Q : Set ℂ} (hQ : Q ⊆ T) : ∫ w in Q, a w ≤ area :=
    setIntegral_mono_set (hInt.mono_set hT) ha (Eventually.of_forall hQ)
  have harea : 0 ≤ area := integral_nonneg_of_ae ha
  by_cases hfz : ‖fderivWithin ℝ f boundaryHalfPlane z‖ = 0
  · change d ^ 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ^ 2 ≤ _
    simpa [hfz] using mul_nonneg (show 0 ≤ 1024 * B by positivity) harea
  obtain ⟨y, hy, r, hr, hrK, hmin, hclose⟩ := exists_weighted_derivative_scale
    hO hf hz.1 (half_pos hd) hc hK (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfz))
  have hQT : boundaryHalfPlane ∩ closedBall y r ⊆ T := by
    intro w hw
    have h := mem_closedBall.mp (hrK hw).2
    have hdist := dist_triangle w z x₀
    change dist w z ≤ d / 2 at h
    change dist w x₀ ≤ dist w z + d at hdist
    exact ⟨hw.1, mem_ball.2 (by linarith)⟩
  have hQS : boundaryHalfPlane ∩ closedBall y r ⊆ S := fun w hw ↦ ⟨hw.1, hK (hrK hw)⟩
  have hsmall₁ : area < d₁ := hsmall.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsmall₂ : area < d₂ := hsmall.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hmain : (r / 8) ^ 2 * ‖fderivWithin ℝ f boundaryHalfPlane y‖ ^ 2 ≤ B * area := by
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
      have hRH : ball y R ⊆ boundaryHalfPlane := fun z hz ↦ (hpos z hz).le
      have hρR : ρ < R := by dsimp [ρ, R]; linarith
      have hRball : ball y R ⊆ boundaryHalfPlane ∩ closedBall y r := fun z hz ↦
        ⟨hRH hz, ball_subset_closedBall
          (ball_subset_ball (by dsimp [R]; linarith : R ≤ r) hz)⟩
      have hρT : ball y ρ ⊆ T := by
        exact ((ball_subset_ball hρR.le).trans hRball).trans hQT
      have hnh (z : ℂ) (hz : z ∈ ball y R) : boundaryHalfPlane ∈ 𝓝 z :=
        mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hpos z hz))
          (fun _ hw ↦ hw.le)
      have hd (z : ℂ) (hz : z ∈ ball y R) :
          boundaryAreaDensity form u univ z = a z := by
        change boundaryAreaDensity form u univ z = boundaryAreaDensity form u boundaryHalfPlane z
        simp only [boundaryAreaDensity, mfderivWithin_univ, mfderivWithin_of_mem_nhds (hnh z hz)]
      have heq := setIntegral_congr_fun (μ := volume) measurableSet_ball
        (fun z hz ↦ hd z (ball_subset_ball hρR.le hz))
      have hi : IntegrableOn (boundaryAreaDensity form u univ) (ball y ρ) :=
        (hInt.mono_set (hρT.trans hT)).congr_fun
          (fun z hz ↦ (hd z (ball_subset_ball hρR.le hz)).symm) measurableSet_ball
      have hηu : MapsTo u (ball y R) (e ⁻¹' ball (e (u y)) η₁) := fun z hz ↦ by
        change dist (f z) (f y) < η₁
        have hη : 2 * c < η₁ := by
          dsimp [c]
          linarith [min_le_left η₁ η₂]
        exact (hclose z ⟨hRH hz, ball_subset_closedBall
          (ball_subset_ball (by dsimp [R]; linarith : R ≤ r) hz)⟩).trans_lt hη
      have hmv := hmv₁ (by dsimp [ρ]; positivity : 0 < ρ) hρR (hu.mono (hRball.trans hQS))
        (fun z hz ↦ by
          have h := hCR z (hQS (hRball hz))
          rw [mfderivWithin_of_mem_nhds (hnh z hz)] at h
          exact h)
        hηu hi (by rw [heq]; exact (hmono hρT).trans_lt hsmall₁)
      rw [heq] at hmv
      rw [fderivWithin_of_mem_nhds (hnh y (mem_ball_self (by dsimp [R]; positivity)))]
      have hlocNonneg : 0 ≤ ∫ z in ball y ρ, a z :=
        setIntegral_nonneg measurableSet_ball fun z hz ↦ areaDensity_nonneg hJ
          (hCR z (hQS (hRball (ball_subset_ball hρR.le hz))))
      exact hmv.trans (mul_le_mul (le_max_left _ _) (hmono hρT) hlocNonneg hB.le)
    · let x : ℂ := y.re
      let R := 3 * r / 4
      let s := r / 2
      let ρ := r / 4
      have hx : x.im = 0 := Complex.ofReal_im _
      have hxy : dist y x = y.im := by
        have heq : y - x = (y.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [x]
        rw [dist_eq_norm, heq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ y.im from hy.1)]
      have hxHy : x ∈ boundaryHalfPlane ∩ closedBall y r := ⟨hx.ge, mem_closedBall.2 (by
        rw [dist_comm, hxy]; linarith [lt_of_not_ge hy₁])⟩
      have hreg : boundaryHalfPlane ∩ ball x R ⊆ boundaryHalfPlane ∩ closedBall y r := fun z hz ↦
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
      have hηu : MapsTo u (boundaryHalfPlane ∩ ball x R) (e ⁻¹' ball (e (u x)) η₂) := fun z hz ↦ by
        change dist (f z) (f x) < η₂
        have hη : 4 * c < η₂ := by dsimp [c]; linarith [min_le_right η₁ η₂]
        calc
          dist (f z) (f x) ≤ dist (f z) (f y) + dist (f y) (f x) := dist_triangle _ _ _
          _ ≤ 2 * c + 2 * c :=
            add_le_add (hclose z (hreg hz)) (by rw [dist_comm]; exact hclose x hxHy)
          _ < η₂ := by linarith
      have hsR : s < R := by dsimp [s, R]; linarith
      have hsT : boundaryHalfPlane ∩ ball x s ⊆ T :=
        (inter_subset_inter_right _ (ball_subset_ball hsR.le)).trans (hreg.trans hQT)
      have hsmallLocal := (hmono hsT).trans_lt hsmall₂
      have hmeasH : MeasurableSet boundaryHalfPlane :=
        (isClosed_le continuous_const Complex.continuous_im).measurableSet
      have hlocNonneg : 0 ≤ ∫ z in boundaryHalfPlane ∩ ball x s, a z :=
        setIntegral_nonneg (hmeasH.inter measurableSet_ball) fun z hz ↦ areaDensity_nonneg hJ
          (hCR z (hQS (hreg ⟨hz.1, ball_subset_ball hsR.le hz.2⟩)))
      have hmv := hmv₂ hx hy.1 (by dsimp [ρ]; positivity : 0 < ρ) hsR hballs
        (hu.mono (hreg.trans hQS)) (fun z hz ↦ hCR z (hQS (hreg hz)))
        (fun z hz hz₀ ↦ huL z ((hQS (hreg ⟨hz₀.ge, hz⟩)).2) hz₀) hηu
        hsmallLocal
      calc
        _ ≤ ρ ^ 2 * ‖fderivWithin ℝ f boundaryHalfPlane y‖ ^ 2 := by dsimp [ρ]; gcongr; linarith
        _ ≤ B₂ * ∫ z in boundaryHalfPlane ∩ ball x s, a z := hmv
        _ ≤ B * area := mul_le_mul (le_max_right _ _) (hmono hsT) hlocNonneg hB.le
  have hprod : r * ‖fderivWithin ℝ f boundaryHalfPlane y‖ / 8 ≥
      min (d / 2 / 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖) c / 8 := by
    linarith only [hmin]
  have hsq : (min (d / 2 / 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖) c / 8) ^ 2 ≤
      B * area := by
    refine (pow_le_pow_left₀ ?_ hprod 2).trans ?_
    · exact div_nonneg (le_min (by positivity) hc.le) (by norm_num)
    · convert hmain using 1
      ring
  have hlt : d / 2 / 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖ < c := by
    by_contra! hn
    rw [min_eq_right hn] at hsq
    have hge : (c / 8) ^ 2 / B ≤ area := (div_le_iff₀ hB).2 (by simpa [mul_comm] using hsq)
    exact (hsmall.trans_le (min_le_right _ _)).not_ge hge
  rw [min_eq_left hlt.le] at hsq
  change d ^ 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ^ 2 ≤ 1024 * B * area
  nlinarith only [hsq]

/-- For a finite-area punctured half-disc in a compact tame target, every open neighbourhood
of its compact Lagrangian boundary contains the image of a sufficiently small punctured
half-disc. The value at the puncture is unrestricted. -/
theorem eventually_boundaryPuncture_mem_lagrangianNeighborhood (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) {u : ℂ → M} {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0)
    (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    {U : Set M} (hU : IsOpen U) (hLU : range i ⊆ U) :
    ∀ᶠ z in 𝓝[boundaryHalfPlane \ {x₀}] x₀, u z ∈ U := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨δ, hδ, C, -, hgrad⟩ := exists_boundaryPuncture_ambient_gradient_bound hJ hL
    hemb.isEmbedding he
  let H₀ := boundaryHalfPlane
  let f := e ∘ u
  let a := boundaryAreaDensity form u H₀
  let ε (r : ℝ) := ∫ z in ball x₀ r, a z ∂(volume.restrict (H₀ ∩ ball x₀ R))
  have hE : Tendsto ε (𝓝 0) (𝓝 0) := henergy.tendsto_setIntegral_ball_nhds_zero x₀
  have hε : Tendsto (fun z ↦ ε (2 * dist z x₀)) (𝓝[H₀ \ {x₀}] x₀) (𝓝 0) := by
    refine hE.comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    exact ((continuous_id.dist continuous_const).const_mul 2).tendsto' x₀ 0 (by simp)
  have hsmall : ∀ᶠ z in 𝓝[H₀ \ {x₀}] x₀,
      (‖z - x₀‖ * ‖fderivWithin ℝ f H₀ z‖) ^ 2 ≤ C * ε (2 * dist z x₀) := by
    filter_upwards [self_mem_nhdsWithin, hε.eventually (gt_mem_nhds hδ),
      nhdsWithin_le_nhds (ball_mem_nhds x₀ (half_pos hR))] with z hz hEδ hzR
    have hsubset : ball x₀ (2 * dist z x₀) ⊆ ball x₀ R :=
      ball_subset_ball (by linarith [mem_ball.mp hzR])
    have hεeq : ε (2 * dist z x₀) = ∫ y in H₀ ∩ ball x₀ (2 * dist z x₀), a y := by
      simp only [ε, Measure.restrict_restrict measurableSet_ball]
      rw [inter_left_comm, inter_eq_left.mpr hsubset]
    rw [hεeq] at hEδ ⊢
    simpa only [← dist_eq_norm, mul_pow] using hgrad hx₀ hu hCR huL henergy
      z ⟨hz.1, hzR, hz.2⟩ hEδ
  have hsqrt :
      Tendsto (fun z ↦ √(C * ε (2 * dist z x₀))) (𝓝[H₀ \ {x₀}] x₀) (𝓝 0) := by
    simpa using (hε.const_mul C).sqrt
  have hDu : Tendsto (fun z ↦ ‖z - x₀‖ * ‖fderivWithin ℝ f H₀ z‖)
      (𝓝[H₀ \ {x₀}] x₀) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hsqrt
    exact hsmall.mono fun _ hz ↦ (le_abs_self _).trans (Real.abs_le_sqrt hz)
  have hf : ContDiffOn ℝ 1 f (H₀ ∩ (ball x₀ R \ {x₀})) :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.of_le (by simp)).comp_contMDiffOn (hu.of_le (by norm_num)))
  have hdiam := tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto
    (u := f) hx₀ (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds x₀ hR)] with z hz hzR
      exact (differentiableWithinAt_inter
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hzR, hz.2⟩)).1
          (hf.differentiableOn_one z ⟨hz.1, hzR, hz.2⟩)) hDu
  obtain ⟨V, hV, hVU⟩ := hemb.isEmbedding.isInducing.isOpen_iff.mp hU
  have hcomp : IsCompact (e '' range i) :=
    (isCompact_range hL.isImmersion.contMDiff.continuous).image he.continuous
  have hcover : e '' range i ⊆ ⋃ _ : Unit, V := by
    rintro y ⟨x, hx, rfl⟩
    refine mem_iUnion.mpr ⟨(), ?_⟩
    change x ∈ e ⁻¹' V
    rw [hVU]
    exact hLU hx
  obtain ⟨η, hη, hLeb⟩ := lebesgue_number_lemma_of_metric hcomp (fun _ : Unit ↦ hV) hcover
  have hdist : Tendsto (fun z ↦ dist z x₀) (𝓝[H₀ \ {x₀}] x₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.dist continuous_const).tendsto' x₀ 0 (dist_self x₀)),
      eventually_mem_nhdsWithin.mono fun _ hz ↦ dist_pos.mpr hz.2⟩
  have hB (r : ℝ) : IsBounded (f '' (H₀ ∩ sphere x₀ r)) :=
    (isCompact_univ.image he.continuous).isBounded.subset
      (image_subset_iff.2 fun z _ ↦ mem_image_of_mem e (mem_univ (u z)))
  filter_upwards [self_mem_nhdsWithin, hdist.eventually (Ioo_mem_nhdsGT hR),
    (hdiam.comp hdist).eventually (gt_mem_nhds hη)] with z hz hrad hosc
  let w := x₀ + ((dist z x₀ : ℝ) : ℂ)
  have hwim : w.im = 0 := by simp [w, hx₀]
  have hwd : dist w x₀ = dist z x₀ := by
    rw [dist_eq_norm]
    simp [w, abs_of_pos hrad.1]
  have hw : w ∈ H₀ ∩ sphere x₀ (dist z x₀) := ⟨hwim.ge, mem_sphere.2 hwd⟩
  have hwL : u w ∈ range i := huL _ ⟨mem_ball.2 (hwd.trans_lt hrad.2), by
    intro heq
    have hne : w = x₀ := heq
    rw [hne, dist_self] at hwd
    exact hrad.1.ne hwd⟩ hwim
  obtain ⟨_, hball⟩ := hLeb (f w) (mem_image_of_mem e hwL)
  have hfz : f z ∈ ball (f w) η := mem_ball.2
    ((dist_le_diam_of_mem (hB _) (mem_image_of_mem f ⟨hz.1, mem_sphere.2 rfl⟩)
      (mem_image_of_mem f hw)).trans_lt hosc)
  have hpre : u z ∈ e ⁻¹' V := hball hfz
  rwa [hVU] at hpre

/-- Continuous removal on a compact tame target, conditional on a radial differential
inequality for the ambient area. The inequality may hold only for sufficiently small radii.
The target chart confinement and the (C^0) limit then follow from the area and the
uniform small-energy gradient estimate. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_areaEuler (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) {u : ℂ → M} {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0)
    (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (hEuler : ∃ r ∈ Ioc 0 R, ∃ α > 0,
      let E (t : ℝ) := ∫ z in boundaryHalfPlane ∩ ball x₀ t,
        boundaryAreaDensity form u boundaryHalfPlane z
      ∀ t ∈ Ioo 0 r, α * E t ≤ t * deriv E t) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) := by
  classical
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨δ, hδ, C, hC, hgrad⟩ := exists_boundaryPuncture_ambient_gradient_bound hJ hL
    hemb.isEmbedding he
  obtain ⟨r, hr, α, hα, hE⟩ := hEuler
  let S := boundaryHalfPlane ∩ (ball x₀ r \ {x₀})
  have hball : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hr.2
  have hsub : S ⊆ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}) :=
    inter_subset_inter_right _ (sdiff_subset_sdiff_left hball)
  have hf : ContDiffOn ℝ 1 (e ∘ u) S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.of_le (by simp)).comp_contMDiffOn ((hu.mono hsub).of_le (by norm_num)))
  have hgrad' := hgrad hx₀ (hu.mono hsub) (fun z hz ↦ hCR z (hsub hz))
    (fun z hz hiz ↦ huL z ⟨hball hz.1, hz.2⟩ hiz)
    (henergy.mono_set (inter_subset_inter_right _ hball))
  let E (t : ℝ) := ∫ z in boundaryHalfPlane ∩ ball x₀ t,
    boundaryAreaDensity form u boundaryHalfPlane z
  have hEa (t : ℝ) (ht : t ∈ Ioo 0 r) : DifferentiableAt ℝ E t := by
    have hcont := continuousOn_boundaryAreaDensity_of_punctured_map (form := form)
      (isOpen_ball.sdiff isClosed_singleton) hu hCR
    have hd := hasDerivAt_upperHalfDiscIntegral (z₀ := x₀)
      (f := boundaryAreaDensity form u boundaryHalfPlane)
      (by simpa only [hx₀, boundaryHalfPlane] using henergy)
      (by simpa only [hx₀, boundaryHalfPlane] using hcont) ⟨ht.1, ht.2.trans_le hr.2⟩
    simpa only [E, hx₀, boundaryHalfPlane] using hd.differentiableAt
  obtain ⟨y, hy⟩ := exists_tendsto_boundaryPuncture_of_energy_euler hx₀ hr.1 hα hC.le hδ hf
    (fun t ht ↦ ⟨hEa t ht, hE t ht⟩) (fun z hz hsmall ↦ by
      simpa only [E, dist_eq_norm, boundaryHalfPlane] using hgrad' z hz (by
        simpa only [E, dist_eq_norm] using hsmall))
  let ray (s : ℝ) := x₀ + (s : ℂ)
  have hray : Tendsto ray (𝓝[>] 0) (𝓝[boundaryHalfPlane \ {x₀}] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous ray).tendsto' 0 x₀ (by simp [ray])), ?_⟩
    exact eventually_mem_nhdsWithin.mono fun s hs ↦
      ⟨by simp [ray, boundaryHalfPlane, hx₀], by simpa [ray] using (mem_Ioi.1 hs).ne'⟩
  have hK : IsCompact (e '' range i) :=
    (isCompact_range hL.isImmersion.contMDiff.continuous).image he.continuous
  have hyL : y ∈ e '' range i := hK.isClosed.mem_of_tendsto (hy.comp hray) (by
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    refine mem_image_of_mem e (huL _ ⟨?_, ?_⟩ (by simp [ray, hx₀]))
    · simpa [ray, mem_ball, dist_eq_norm, abs_of_pos hs.1] using hs.2
    · simpa [ray] using hs.1.ne')
  obtain ⟨q, hq, rfl⟩ := hyL
  have hlim : Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) := by
    rw [hemb.isEmbedding.isInducing.nhds_eq_comap, tendsto_comap_iff]
    exact hy
  refine ⟨q, hq, hlim, continuousOn_update_iff.2 ⟨?_, ?_⟩⟩
  · rw [inter_sdiff_assoc]
    exact hu.continuousOn
  · intro _
    exact hlim.mono_left (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1.1, hz.2⟩)

end Boundary

end Global

end JainFirst
