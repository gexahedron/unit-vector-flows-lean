module

public import JainFirst.CompactnessG3bManifold
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Hofer
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity
import TauCeti.Geometry.Symplectic.Manifold.Darboux
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Existence of the limit at a finite-area interior puncture

A `C³` pseudoholomorphic map on a punctured disc into a compact boundaryless symplectic
manifold with a smooth tame almost complex structure and finite symplectic area has a limit
at the puncture. Consequently it extends smoothly across the puncture.

The proof has three steps.

* In a Whitney embedding `e`, the derivative of `e ∘ u` satisfies
  `|z - z₀| ‖d(e ∘ u)(z)‖ → 0`. A first-exit scale from Hofer's lemma makes the image of a
  small source ball lie in one chart of a uniform mean-value estimate.
* Hence the images of the annuli `ρ ≤ |z - z₀| ≤ 4ρ` have small diameter for small `ρ`.
* Fix a cluster point `q` of `u` at the puncture and a Darboux chart at `q`. If one point of
  a small circle lands near `q`, the long-cylinder estimate in the Darboux chart and the
  small images of the collars show inductively that every annulus `2⁻ᵏ ρ ≤ |z - z₀| ≤ ρ`
  stays in a compact part of the chart. The coordinate removable-singularity theorem then
  gives the limit.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Topology Real

namespace JainFirst

section Charts

variable {E H M V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem puncture_exists_chartBall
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
private theorem puncture_exists_norm_fderivWithin_comp_le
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

private theorem puncture_chart_interior_energy_estimate {form : SmoothTwoForm I M}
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
  obtain ⟨A, hA, hcomp⟩ := puncture_exists_norm_fderivWithin_comp_le ψ hK hKψ he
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

private theorem puncture_uniform_chart_patches {M W : Type*} [TopologicalSpace M]
    [MetricSpace W] {e : M → W} (he : IsEmbedding e) {S : Set M} (hS : IsCompact S)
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
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem puncture_areaDensity_nonneg {S : Set ℂ} {u : ℂ → M} {z : ℂ}
    (hJ : form.Tames J)
    (hCR : mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    0 ≤ boundaryAreaDensity form u S z := by
  rw [boundaryAreaDensity, hCR]
  by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ h).le

private theorem puncture_uniform_interior_estimate (hJ : form.Tames J)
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
  choose U K hU hpU hUψ hK hKψ hUK using fun p : M ↦ puncture_exists_chartBall (ψ p) (hψ p)
  choose δ hδ C hC hmv using
    fun p : M ↦ puncture_chart_interior_energy_estimate hJ (ψ p) (hK p) (hKψ p) he
  have hcover : (univ : Set M) ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ :=
    puncture_uniform_chart_patches hemb isCompact_univ hU hcover hδ hC
  refine ⟨η, hη, d, hd, B, hB, fun u z r R hr hrR hu hc huη hi hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb (u z) (mem_univ _)
  have huU : MapsTo u (ball z R) (U p) := huη.mono_right hp
  have hloc := hmv p hr hrR hu (huU.mono_right (hUψ p)) hc
    (fun w hw ↦ hUK p (huU (ball_subset_ball hrR.le hw))) hi (hsmall.trans_le hdδ)
  refine hloc.trans (mul_le_mul_of_nonneg_right hCB ?_)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ puncture_areaDensity_nonneg hJ ?_
  simpa only [mfderivWithin_univ] using hc w (ball_subset_ball hrR.le hw)

end Global

private theorem puncture_setIntegral_le {a : ℂ → ℝ} {P S : Set ℂ} (hP : MeasurableSet P)
    (ha : IntegrableOn a P) (hnn : ∀ z ∈ P, 0 ≤ a z) {z₀ : ℂ} {ρ : ℝ}
    (hS : S ⊆ ball z₀ ρ ∩ P) :
    ∫ z in S, a z ≤ ∫ z in ball z₀ ρ, a z ∂(volume.restrict P) := by
  rw [Measure.restrict_restrict measurableSet_ball]
  exact setIntegral_mono_set (ha.mono_set inter_subset_right)
    (ae_restrict_of_forall_mem (measurableSet_ball.inter hP) fun z hz ↦ hnn z hz.2)
    (ae_of_all _ fun x hx ↦ hS hx)

/-- Two points of an annulus `ρ ≤ |w - z₀| ≤ 4ρ` near a puncture have close images when
`|z - z₀| ‖df(z)‖ → 0`: join them by a radial segment and an arc. -/
private theorem puncture_annulus_dist_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℂ → W} {z₀ : ℂ} (hdiff : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ f z)
    (hd : Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ f z‖) (𝓝[≠] z₀) (𝓝 0))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ w w' : ℂ, ρ ≤ ‖w - z₀‖ → ‖w - z₀‖ ≤ 4 * ρ →
      ρ ≤ ‖w' - z₀‖ → ‖w' - z₀‖ ≤ 4 * ρ → dist (f w) (f w') < τ := by
  let ε := τ / 8
  have hε : 0 < ε := by positivity
  have hev := hdiff.and (hd.eventually (eventually_lt_nhds hε))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨s, hs, hsP⟩ := hev
  refine ⟨s / 4, by positivity, fun ρ hρ hρs w w' hw₁ hw₂ hw'₁ hw'₂ ↦ ?_⟩
  -- On the annulus, `f` is differentiable with `‖df(x)‖ ≤ ε / |x - z₀|`.
  have hann (x : ℂ) (h₁ : ρ ≤ ‖x - z₀‖) (h₂ : ‖x - z₀‖ ≤ 4 * ρ) :
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ ε / ‖x - z₀‖ := by
    have hx : 0 < ‖x - z₀‖ := hρ.trans_le h₁
    have h := hsP (show dist x z₀ < s by rw [dist_eq_norm]; linarith)
      (show x ∈ ({z₀}ᶜ : Set ℂ) from fun hx' ↦ by simp [show x = z₀ from hx'] at hx)
    refine ⟨h.1, (le_div_iff₀ hx).2 ?_⟩
    rw [mul_comm]
    exact h.2.le
  set r := ‖w - z₀‖ with hr_def
  set r' := ‖w' - z₀‖ with hr'_def
  have hr : 0 < r := hρ.trans_le hw₁
  have hr' : 0 < r' := hρ.trans_le hw'₁
  let v := z₀ + (r' / r) • (w - z₀)
  have hv : ‖v - z₀‖ = r' := by
    rw [show v - z₀ = (r' / r) • (w - z₀) by simp [v], norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr' hr), ← hr_def, div_mul_cancel₀ _ hr.ne']
  -- The radial segment from `w` to `v`.
  have hseg (x : ℂ) (hx : x ∈ segment ℝ w v) : ρ ≤ ‖x - z₀‖ ∧ ‖x - z₀‖ ≤ 4 * ρ := by
    obtain ⟨p, t, hp, ht, hpt, rfl⟩ := hx
    have heq : p • w + t • v - z₀ = (p + t * (r' / r)) • (w - z₀) := by
      rw [show p = 1 - t by linarith]
      simp only [v]
      module
    have hnorm : ‖p • w + t • v - z₀‖ = p * r + t * r' := by
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← hr_def, add_mul,
        mul_assoc, div_mul_cancel₀ _ hr.ne']
    rw [hnorm]
    constructor <;> nlinarith
  have hrad : ‖f v - f w‖ ≤ ε / ρ * ‖v - w‖ :=
    (convex_segment w v).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hann x (hseg x hx).1 (hseg x hx).2).1)
      (fun x hx ↦ (hann x (hseg x hx).1 (hseg x hx).2).2.trans
        (div_le_div_of_nonneg_left hε.le hρ (hseg x hx).1))
      (left_mem_segment ℝ w v) (right_mem_segment ℝ w v)
  have hvw : ‖v - w‖ ≤ 3 * ρ := by
    have h : v - w = (r' / r - 1) • (w - z₀) := by simp only [v]; module
    rw [h, norm_smul, Real.norm_eq_abs, ← hr_def, show r' / r - 1 = (r' - r) / r by field_simp,
      abs_div, abs_of_pos hr, div_mul_cancel₀ _ hr.ne']
    rw [abs_le]
    constructor <;> linarith
  have hrad' : ‖f v - f w‖ ≤ 3 * ε := by
    calc
      _ ≤ ε / ρ * (3 * ρ) := hrad.trans (mul_le_mul_of_nonneg_left hvw (by positivity))
      _ = 3 * ε := by field_simp
  -- The arc of the circle of radius `r'`.
  have hsph (x : ℂ) (hx : x ∈ sphere z₀ r') : ‖x - z₀‖ = r' := by
    simpa [dist_eq_norm] using hx
  have hsphd (x : ℂ) (hx : x ∈ sphere z₀ r') : DifferentiableAt ℝ f x :=
    (hann x (by rw [hsph x hx]; exact hw'₁) (by rw [hsph x hx]; exact hw'₂)).1
  have hdiam : diam (f '' sphere z₀ r') ≤ π * r' * (ε / r') :=
    diam_image_sphere_le_of_norm_fderiv_le hr'.le hsphd fun x hx ↦ by
      simpa only [hsph x hx] using
        (hann x (by rw [hsph x hx]; exact hw'₁) (by rw [hsph x hx]; exact hw'₂)).2
  have hbdd : Bornology.IsBounded (f '' sphere z₀ r') :=
    ((isCompact_sphere z₀ r').image_of_continuousOn
      fun x hx ↦ (hsphd x hx).continuousAt.continuousWithinAt).isBounded
  have harc : dist (f v) (f w') ≤ π * ε := by
    refine (dist_le_diam_of_mem hbdd (mem_image_of_mem f (show v ∈ sphere z₀ r' by
      simpa [dist_eq_norm] using hv)) (mem_image_of_mem f (show w' ∈ sphere z₀ r' by
      simp [hr'_def]))).trans (hdiam.trans_eq ?_)
    field_simp
  calc
    dist (f w) (f w') ≤ dist (f w) (f v) + dist (f v) (f w') := dist_triangle _ _ _
    _ ≤ 3 * ε + π * ε := by
      rw [dist_eq_norm, norm_sub_rev]
      exact add_le_add hrad' harc
    _ < τ := by
      have := Real.pi_le_four
      dsimp [ε]
      nlinarith

/-- A continuous injection of a compact space separates a closed set from the complement of
an open neighbourhood by a uniform distance. -/
private theorem puncture_exists_dist_lt_mem {M F : Type*} [TopologicalSpace M] [CompactSpace M]
    [MetricSpace F] {e : M → F} (he : Continuous e) (hinj : Injective e) {C O : Set M}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ τ > 0, ∀ x ∈ C, ∀ y, dist (e y) (e x) < τ → y ∈ O := by
  have hs : IsCompact (e '' C) := hC.isCompact.image he
  have ht : IsOpen (e '' Oᶜ)ᶜ :=
    (hO.isClosed_compl.isCompact.image he).isClosed.isOpen_compl
  have hst : e '' C ⊆ (e '' Oᶜ)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy (hinj hyx ▸ hCO hx)
  obtain ⟨τ, hτ, hsub⟩ := hs.exists_thickening_subset_open ht hst
  refine ⟨τ, hτ, fun x hx y hy ↦ ?_⟩
  by_contra hyO
  exact hsub (mem_thickening_iff.2 ⟨e x, mem_image_of_mem e hx, hy⟩) ⟨y, hyO, rfl⟩

section Limit

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- In a smooth embedding of a compact target, the derivative of a finite-area
pseudoholomorphic punctured disc decays faster than the inverse distance to the puncture. -/
private theorem puncture_tendsto_norm_mul_norm_fderiv (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀})) :
    Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ (e ∘ u) z‖) (𝓝[≠] z₀) (𝓝 0) := by
  obtain ⟨η, hη, d, hd, B, hB, hmv⟩ := puncture_uniform_interior_estimate hJ hemb he
  let P := ball z₀ R \ {z₀}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  let f := e ∘ u
  have hf : ContDiffOn ℝ 3 f P :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hu)
  have hdf : ContinuousOn (fderiv ℝ f) P := hf.continuousOn_fderiv_of_isOpen hP (by norm_num)
  have hdiff (z : ℂ) (hz : z ∈ P) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hP.mem_nhds hz)).differentiableAt (by norm_num)
  let a := boundaryAreaDensity form u univ
  have ha (z : ℂ) (hz : z ∈ P) : 0 ≤ a z :=
    puncture_areaDensity_nonneg hJ (by simpa only [mfderivWithin_univ] using hCR z hz)
  let ε : ℝ → ℝ := fun ρ ↦ ∫ y in ball z₀ ρ, a y ∂(volume.restrict P)
  have hε : Tendsto ε (𝓝 0) (𝓝 0) := harea.tendsto_setIntegral_ball_nhds_zero z₀
  have hεz : Tendsto (fun z ↦ ε (2 * ‖z - z₀‖)) (𝓝[≠] z₀) (𝓝 0) :=
    hε.comp ((((continuous_id.sub continuous_const).norm.const_mul 2).tendsto' z₀ 0
      (by simp)).mono_left nhdsWithin_le_nhds)
  have hkey (c : ℝ) (hc : 0 < c) (hcη : 4 * c < η) :
      ∀ᶠ z in 𝓝[≠] z₀, ‖z - z₀‖ * ‖fderiv ℝ f z‖ < 8 * c := by
    have hθ : 0 < min d (c ^ 2 / (4 * B)) := lt_min hd (by positivity)
    filter_upwards [self_mem_nhdsWithin, hεz.eventually (gt_mem_nhds hθ),
      nhdsWithin_le_nhds (ball_mem_nhds z₀ (half_pos hR))] with z hz hzε hzR
    by_contra! hbig
    set D := ‖z - z₀‖ with hD_def
    have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hDR : D < R / 2 := by simpa only [mem_ball, dist_eq_norm] using hzR
    let s := D / 2
    have hs : 0 < s := by positivity
    have hXP : closedBall z s ⊆ P := by
      intro y hy
      have hy' : dist y z ≤ D / 2 := hy
      rw [dist_eq_norm] at hy'
      refine ⟨?_, fun h ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm]
        calc ‖y - z₀‖ = ‖(y - z) + (z - z₀)‖ := by congr 1; ring
          _ ≤ ‖y - z‖ + ‖z - z₀‖ := norm_add_le _ _
          _ < R := by linarith
      · rw [mem_singleton_iff] at h
        rw [h, norm_sub_rev] at hy'
        linarith
    let X := closedBall z s
    have : CompleteSpace X := isClosed_closedBall.completeSpace_coe
    let ϕ : X → ℝ := X.domRestrict fun x ↦ ‖fderiv ℝ f x‖
    have hϕ : Continuous ϕ := (hdf.norm.mono hXP).domRestrict
    obtain ⟨ε', hε', x', hε's, hx'z, hprod, hbound⟩ :=
      hofer (X := X) ⟨z, mem_closedBall_self hs.le⟩ (s / 4) (by positivity) hϕ
        (fun _ ↦ norm_nonneg _)
    set y : ℂ := (x' : ℂ)
    set Dy := ‖fderiv ℝ f y‖
    have hcprod : c ≤ ε' * Dy := by
      have h : s / 4 * ‖fderiv ℝ f z‖ ≤ ε' * Dy := hprod
      have h' : s / 4 * ‖fderiv ℝ f z‖ = D * ‖fderiv ℝ f z‖ / 8 := by ring
      linarith
    have hDy : 0 < Dy := by
      by_contra! h
      nlinarith [norm_nonneg (fderiv ℝ f y)]
    let r := c / Dy
    have hr : 0 < r := div_pos hc hDy
    have hrε : r ≤ ε' := (div_le_iff₀ hDy).2 hcprod
    have hrD : r * Dy = c := div_mul_cancel₀ _ hDy.ne'
    have hyz : dist y z ≤ s / 2 := by
      have h : dist x' ⟨z, mem_closedBall_self hs.le⟩ ≤ 2 * (s / 4) := hx'z
      rw [Subtype.dist_eq] at h
      linarith
    have hball : closedBall y r ⊆ X := fun w hw ↦ by
      have hw' : dist w y ≤ r := hw
      change dist w z ≤ s
      linarith [dist_triangle w y z]
    have hbd (w : ℂ) (hw : w ∈ closedBall y r) : ‖fderiv ℝ f w‖ ≤ 2 * Dy := by
      have h := hbound ⟨w, hball hw⟩ (by
        rw [Subtype.dist_eq, dist_comm]
        exact (mem_closedBall.mp hw).trans hrε)
      simpa [ϕ] using h
    have hclose (w : ℂ) (hw : w ∈ closedBall y r) : ‖f w - f y‖ ≤ 2 * c := by
      have h := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx ↦ hdiff x (hXP (hball hx))) hbd (mem_closedBall_self hr.le) hw
      calc
        _ ≤ 2 * Dy * ‖w - y‖ := h
        _ ≤ 2 * Dy * r := by
          gcongr
          simpa only [dist_eq_norm] using mem_closedBall.mp hw
        _ = 2 * c := by rw [mul_assoc, mul_comm Dy r, hrD]
    have hballP : ball y r ⊆ P := ball_subset_closedBall.trans (hball.trans hXP)
    have huη : MapsTo u (ball y r) (e ⁻¹' ball (e (u y)) η) := fun w hw ↦ by
      change dist (f w) (f y) < η
      rw [dist_eq_norm]
      linarith [hclose w (ball_subset_closedBall hw)]
    have hsub : ball y (r / 2) ⊆ ball z₀ (2 * D) ∩ P := by
      intro w hw
      refine ⟨?_, hballP (ball_subset_ball (by linarith) hw)⟩
      have hw' : dist w y < r / 2 := hw
      rw [mem_ball]
      have : r ≤ s / 4 := hrε.trans hε's
      have hzz : dist z z₀ = D := by rw [dist_eq_norm]
      have hsD : s = D / 2 := rfl
      linarith [dist_triangle4 w y z z₀]
    have hint : (∫ w in ball y (r / 2), a w) ≤ ε (2 * D) :=
      puncture_setIntegral_le hP.measurableSet harea ha hsub
    have hloc := hmv (half_pos hr) (by linarith) (hu.mono hballP)
      (fun w hw ↦ hCR w (hballP hw)) huη
      (harea.mono_set ((ball_subset_ball (by linarith)).trans hballP))
      (hint.trans_lt (hzε.trans_le (min_le_left _ _)))
    have hlow : c ^ 2 / 4 = (r / 2) ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by
      rw [← hrD]; ring
    have hup : B * ε (2 * D) < c ^ 2 / 4 := by
      have h := hzε.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      linarith
    have := hloc.trans (mul_le_mul_of_nonneg_left hint hB.le)
    change (r / 2) ^ 2 * ‖fderiv ℝ f y‖ ^ 2 ≤ _ at this
    linarith
  refine tendsto_order.2 ⟨fun b hb ↦ Eventually.of_forall fun z ↦ hb.trans_le (by positivity),
    fun b hb ↦ ?_⟩
  let c := min (η / 8) (b / 16)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  filter_upwards [hkey c hc (by linarith [min_le_left (η / 8) (b / 16)])] with z hz
  linarith [min_le_right (η / 8) (b / 16)]

/-- **Existence of the puncture limit.** A `C³` pseudoholomorphic map on a punctured disc
into a compact Hausdorff boundaryless symplectic manifold, for a smooth tame almost complex
structure, has a limit at the puncture when its symplectic area is finite. -/
theorem exists_tendsto_nhdsNE_of_finite_area [T2Space M]
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀})) :
    ∃ q, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  let P := ball z₀ R \ {z₀}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  let f := e ∘ u
  have hf : ContDiffOn ℝ 3 f P :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hu)
  have hdiffev : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ f z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hR)]
      with z hz hzR
    exact (hf.contDiffAt (hP.mem_nhds ⟨hzR, hz⟩)).differentiableAt (by norm_num)
  have hA := puncture_tendsto_norm_mul_norm_fderiv hJ hemb.isEmbedding he hR hu hCR harea
  have ha (z : ℂ) (hz : z ∈ P) : 0 ≤ boundaryAreaDensity form u univ z :=
    puncture_areaDensity_nonneg hJ (by simpa only [mfderivWithin_univ] using hCR z hz)
  -- A cluster point of `u` at the puncture, and a Darboux chart there.
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_mapClusterPt (f := 𝓝[≠] z₀) (u := u)
    (le_principal_iff.2 univ_mem)
  obtain ⟨m, χ, hqχ, hχq, hχform⟩ := hω.exists_standardDarbouxChart q
  let G := EuclideanSpace ℝ (Fin m)
  let V := WithLp 2 (G × G)
  let A : (G × G) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ G G).symm
  let ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞ := χ.trans A.toPartialDiffeomorph
  let ω₀ : SymplecticForm V := (stdSymplecticForm (V := G)).transport A.toLinearEquiv
  let J₀ := (AlmostComplexStructure.product G).transport A.toLinearEquiv
  have hg (v w : V) : ω₀ v (J₀ w) = ⟪v, w⟫_ℝ := by
    simp [ω₀, J₀, A, stdSymplecticForm_apply, AlmostComplexStructure.product_apply]
    exact (WithLp.prod_inner_apply v w).symm
  have hψcoe : (ψ : M → V) = (A : (G × G) → V) ∘ χ := by
    rw [show ψ = _ from rfl, PartialDiffeomorph.coe_trans,
      ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]; rfl
  have hψsource : ψ.source = χ.source := by
    ext x
    rw [show ψ = _ from rfl, PartialDiffeomorph.trans_source]
    simp [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hq' : q ∈ ψ.source := by rwa [hψsource]
  have hψq : ψ q = 0 := by
    rw [hψcoe, Function.comp_apply, hχq, map_zero]
  have hψform (x : M) (hx : x ∈ ψ.source) (v w : TangentSpace I x) :
      form.eval₂ x v w =
        ω₀ (mfderiv I 𝓘(ℝ, V) ψ x v) (mfderiv I 𝓘(ℝ, V) ψ x w) := by
    have hx' : x ∈ χ.source := hψsource ▸ hx
    have hD (t : TangentSpace I x) :
        (mfderiv I 𝓘(ℝ, V) ψ x t : V) = A (mvfderiv I χ x t) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply (ψ : M → V) x t, hψcoe]
      exact A.toContinuousLinearMap.mvfderiv_comp_apply
        (χ.mdifferentiableAt (by simp) hx') t
    have hωA (a b : G × G) : ω₀ (A a) (A b) = stdSymplecticForm a b := by
      change ((stdSymplecticForm (V := G)).transport A.toLinearEquiv)
        (A.toLinearEquiv a) (A.toLinearEquiv b) = _
      simp only [SymplecticForm.transport_apply, LinearEquiv.symm_apply_apply]
    rw [hD v, hD w, hωA]
    exact hχform x hx' v w
  have hωchart (y : V) (hy : y ∈ ψ.target) (v w : V) :
      boundaryChartForm form ψ y ![v, w] = ω₀ v w := by
    let x := ψ.symm y
    have hx : x ∈ ψ.source := ψ.map_target hy
    have hxy : ψ x = y := ψ.right_inv hy
    obtain ⟨v', hv'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective v
    obtain ⟨w', hw'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective w
    have he := (boundaryChartForm_apply_mfderiv form ψ hx v' w').trans (hψform x hx v' w')
    rw [hv', hw'] at he
    calc
      _ = boundaryChartForm form ψ (ψ x) ![v, w] :=
        congrArg (fun a : V ↦ boundaryChartForm form ψ a ![v, w]) hxy.symm
      _ = ω₀ v w := he
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 ψ.open_target 0 (hψq ▸ ψ.map_source hq')
  let K := closedBall (0 : V) (ρ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKW : K ⊆ ψ.target := (closedBall_subset_ball (by linarith)).trans hρW
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hJsq (y : V) (hy : y ∈ K) (w : V) : J' y (J' y w) = -w := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKW hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKW hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKW hy)) w
  obtain ⟨ct, _, hct, _, hbound⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKW
  have htameK (y : V) (hy : y ∈ K) (w : V) : ct * ‖w‖ ^ 2 ≤ ω₀ w (J' y w) := by
    have h₁ := (hbound _ hy w).1
    rwa [hωchart _ (hKW hy)] at h₁
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKW)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_closedBall_self (by positivity)))
  obtain ⟨δN, hδN, hneck⟩ := ω₀.exists_pos_forall_norm_sub_le_annulus (J₀ := J₀) hg
    ψ.open_target (hJ'.of_le (by simp)) hK hKW hJsq
  -- Points of `M` close to the compact part `Cs` of the chart lie in the chart ball `Os`.
  let Cs : Set M := ψ.source ∩ ψ ⁻¹' closedBall 0 (3 * ρ / 8)
  let Os : Set M := ψ.source ∩ ψ ⁻¹' ball 0 (ρ / 2)
  have hcb : closedBall (0 : V) (3 * ρ / 8) ⊆ ψ.target :=
    (closedBall_subset_ball (by linarith)).trans hρW
  have hCs : IsClosed Cs := by
    have h : Cs = ψ.symm '' closedBall 0 (3 * ρ / 8) := by
      ext x
      constructor
      · rintro ⟨hx, hxb⟩
        exact ⟨ψ x, hxb, ψ.left_inv hx⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨ψ.map_target (hcb hy), ?_⟩
        exact (congrArg (· ∈ closedBall (0 : V) (3 * ρ / 8)) (ψ.right_inv (hcb hy))).mpr hy
    rw [h]
    exact ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.symm.contMDiffOn.continuousOn.mono hcb)).isClosed
  have hOs : IsOpen Os :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hCsOs : Cs ⊆ Os := fun x hx ↦ ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
  have hOsK (x : M) (hx : x ∈ Os) : x ∈ ψ.source ∧ ψ x ∈ K :=
    ⟨hx.1, ball_subset_closedBall hx.2⟩
  obtain ⟨τ, hτ, hconv⟩ :=
    puncture_exists_dist_lt_mem hemb.continuous hemb.injective hCs hOs hCsOs
  obtain ⟨ρ₁, hρ₁, hsmall⟩ := puncture_annulus_dist_lt hdiffev hA hτ
  -- The curve in the chart, where it is defined.
  let T := P ∩ u ⁻¹' ψ.source
  have hT : IsOpen T := hu.continuousOn.isOpen_inter_preimage hP ψ.open_source
  let g := ψ ∘ u
  obtain ⟨hgT, htrT⟩ := lagrangianBoundaryChart_transport form J ψ hT.uniqueDiffOn
    (hu.mono inter_subset_left) (fun _ hz ↦ hz.2) (fun z hz ↦ by
      rw [mfderivWithin_of_mem_nhds (hT.mem_nhds hz)]
      exact hCR z hz.1)
  have hCRg (z : ℂ) (hz : z ∈ T) : fderiv ℝ g z Complex.I = J' (g z) (fderiv ℝ g z 1) := by
    simpa only [g, J', Function.comp_apply, fderivWithin_of_mem_nhds (hT.mem_nhds hz)]
      using (htrT z hz).1
  have hareag (z : ℂ) (hz : z ∈ T) : boundaryAreaDensity form u univ z =
      ω₀ (fderiv ℝ g z 1) (J' (g z) (fderiv ℝ g z 1)) := by
    have he := (htrT z hz).2
    rw [fderivWithin_of_mem_nhds (hT.mem_nhds hz), hωchart _ (ψ.map_source hz.2)] at he
    change boundaryAreaDensity form u T z = ω₀ (fderiv ℝ g z 1) (fderiv ℝ g z Complex.I) at he
    rw [hCRg z hz] at he
    simpa only [boundaryAreaDensity, mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hT.mem_nhds hz)] using he
  have hgK (z : ℂ) (hz : z ∈ T) (hzK : g z ∈ K) :
      ct * ‖fderiv ℝ g z 1‖ ^ 2 ≤ boundaryAreaDensity form u univ z := by
    rw [hareag z hz]
    exact htameK _ hzK _
  -- The smallness threshold for the energy near the puncture.
  let Λ := (1 + Mb) * (2 * π + (1 + Mb) ^ 2 / ct)
  have hΛ : 0 < Λ := by positivity
  let θ := ct * min δN (π / 32 * (ρ / (16 * Λ)) ^ 2)
  have hθ : 0 < θ := mul_pos hct (lt_min hδN (by positivity))
  let εf : ℝ → ℝ := fun r ↦ ∫ y in ball z₀ r, boundaryAreaDensity form u univ y
    ∂(volume.restrict P)
  have hε : Tendsto εf (𝓝 0) (𝓝 0) := harea.tendsto_setIntegral_ball_nhds_zero z₀
  have hεz : Tendsto (fun z ↦ εf (2 * ‖z - z₀‖)) (𝓝[≠] z₀) (𝓝 0) :=
    hε.comp ((((continuous_id.sub continuous_const).norm.const_mul 2).tendsto' z₀ 0
      (by simp)).mono_left nhdsWithin_le_nhds)
  -- A point `z₁` close to the puncture whose image lies close to `q`.
  have hO4 : ψ.source ∩ ψ ⁻¹' ball 0 (ρ / 4) ∈ 𝓝 q :=
    (ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball).mem_nhds
      ⟨hq', by simp [hψq, hρ]⟩
  have hfreq := mapClusterPt_iff_frequently.1 hq _ hO4
  have hev : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ ∧ εf (2 * ‖z - z₀‖) < θ ∧
      ‖z - z₀‖ < min (R / 2) ρ₁ := by
    filter_upwards [self_mem_nhdsWithin, hεz.eventually (gt_mem_nhds hθ),
      nhdsWithin_le_nhds (ball_mem_nhds z₀ (lt_min (half_pos hR) hρ₁))] with z hz h₁ h₂
    exact ⟨hz, h₁, by simpa [dist_eq_norm] using h₂⟩
  obtain ⟨z₁, ⟨hz₁s, hz₁b⟩, hz₁ne, hz₁E, hz₁r⟩ := (hfreq.and_eventually hev).exists
  set b := ‖z₁ - z₀‖ with hb_def
  have hb : 0 < b := norm_pos_iff.2 (sub_ne_zero.2 hz₁ne)
  have hbR : b < R / 2 := hz₁r.trans_le (min_le_left _ _)
  have hbρ₁ : b < ρ₁ := hz₁r.trans_le (min_le_right _ _)
  have hgz₁ : ‖g z₁‖ < ρ / 4 := by simpa [g] using hz₁b
  have hz₁Cs : u z₁ ∈ Cs := ⟨hz₁s, by
    rw [mem_preimage, mem_closedBall, dist_zero_right]
    change ‖g z₁‖ ≤ 3 * ρ / 8
    linarith⟩
  have hmemP (w : ℂ) (h₁ : 0 < ‖w - z₀‖) (h₂ : ‖w - z₀‖ ≤ 3 * b / 2) : w ∈ P := by
    refine ⟨by rw [mem_ball, dist_eq_norm]; linarith, fun h ↦ ?_⟩
    rw [mem_singleton_iff] at h
    simp [h] at h₁
  -- The bootstrap: every annulus `3b/2⁻ᵏ/8 ≤ |w - z₀| ≤ 3b/2` stays in the chart.
  let S : ℝ → Prop := fun r ↦ ∀ w : ℂ, r ≤ ‖w - z₀‖ → ‖w - z₀‖ ≤ 3 * b / 2 →
    u w ∈ ψ.source ∧ ψ (u w) ∈ K
  have hbase : S (3 * b / 8) := fun w h₁ h₂ ↦ hOsK _ (hconv _ hz₁Cs _
    (hsmall (3 * b / 8) (by positivity) (by linarith) w z₁ h₁ (by linarith) (by linarith)
      (by linarith)))
  have hstep (r : ℝ) (hr : 0 < r) (hrb : r ≤ 3 * b / 8) (hS : S r) : S (r / 2) := by
    intro w h₁ h₂
    by_cases hw : r ≤ ‖w - z₀‖
    · exact hS w hw h₂
    push Not at hw
    let Ann := {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}
    have hAT : Ann ⊆ T := fun z hz ↦ ⟨hmemP z (hr.trans_le hz.1) hz.2, (hS z hz.1 hz.2).1⟩
    have hAK (z : ℂ) (hz : z ∈ Ann) : g z ∈ K := (hS z hz.1 hz.2).2
    have hAsub : Ann ⊆ ball z₀ (2 * b) ∩ P := fun z hz ↦
      ⟨by rw [mem_ball, dist_eq_norm]; linarith [hz.2], (hAT hz).1⟩
    have hAcpt : IsCompact Ann := isCompact_setOf_le_norm_sub_le z₀ r (3 * b / 2)
    have hcontA : ContinuousOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) Ann :=
      (((hgT.continuousOn_fderiv_of_isOpen hT (by norm_num)).clm_apply
        continuousOn_const).norm.pow 2).mono hAT
    have hEA : ct * ∫ z in Ann, ‖fderiv ℝ g z 1‖ ^ 2 ≤ εf (2 * b) := by
      rw [← integral_const_mul]
      refine (setIntegral_mono_on ((hcontA.integrableOn_compact hAcpt).const_mul ct)
        (harea.mono_set (hAsub.trans inter_subset_right)) hAcpt.measurableSet
        fun z hz ↦ hgK z (hAT hz) (hAK z hz)).trans ?_
      exact puncture_setIntegral_le hP.measurableSet harea ha hAsub
    have hEsmall : ∫ z in Ann, ‖fderiv ℝ g z 1‖ ^ 2 <
        min δN (π / 32 * (ρ / (16 * Λ)) ^ 2) :=
      lt_of_mul_lt_mul_left (hEA.trans_lt hz₁E) hct.le
    let w₂ : ℂ := z₀ + ((2 * r : ℝ) : ℂ)
    have hw₂ : ‖w₂ - z₀‖ = 2 * r := by
      simp only [w₂, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    have hneck' := hneck (u := g) (z₀ := z₀) (a := r) (b := 3 * b / 2) (c := ct) (M := Mb)
      hr hct (fun z hz ↦ hgT.contDiffAt (hT.mem_nhds (hAT hz)))
      (fun z hz ↦ hCRg z (hAT hz)) (fun z hz v ↦ htameK _ (hAK z hz) v)
      (fun z hz ↦ hMb _ (hAK z hz)) hAK (hEsmall.trans_le (min_le_left _ _))
      (r₁ := 2 * r) (r₂ := b) le_rfl (by linarith)
      w₂ ⟨hw₂.ge, by rw [hw₂]; linarith⟩ z₁ ⟨by linarith, le_rfl⟩
    rw [div_self (by positivity : 2 * r ≠ 0),
      show 3 * b / (2 * (3 * b / 2)) = 1 by field_simp, Real.one_rpow] at hneck'
    have hsq : √(32 * (∫ z in Ann, ‖fderiv ℝ g z 1‖ ^ 2) / π) < ρ / (16 * Λ) := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ Real.pi_pos]
      have := hEsmall.trans_le (min_le_right _ _)
      nlinarith [Real.pi_pos]
    have hg₂ : ‖g w₂ - g z₁‖ ≤ ρ / 8 := by
      calc
        _ ≤ Λ * √(32 * (∫ z in Ann, ‖fderiv ℝ g z 1‖ ^ 2) / π) * (1 + 1) := hneck'
        _ ≤ Λ * (ρ / (16 * Λ)) * (1 + 1) := by gcongr
        _ = ρ / 8 := by field_simp; ring
    have hw₂S := hS w₂ (by rw [hw₂]; linarith) (by rw [hw₂]; linarith)
    have hw₂Cs : u w₂ ∈ Cs := ⟨hw₂S.1, by
      rw [mem_preimage, mem_closedBall, dist_zero_right]
      change ‖g w₂‖ ≤ 3 * ρ / 8
      linarith [norm_sub_norm_le (g w₂) (g z₁)]⟩
    exact hOsK _ (hconv _ hw₂Cs _ (hsmall (r / 2) (by positivity) (by linarith) w w₂ h₁
      (by linarith) (by rw [hw₂]; linarith) (by rw [hw₂]; linarith)))
  have hall (k : ℕ) : S (3 * b / 8 / 2 ^ k) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := hstep _ (by positivity)
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) ih
      rwa [div_div, ← pow_succ] at h
  let P' := ball z₀ (3 * b / 2) \ {z₀}
  have hP'S (w : ℂ) (hw : w ∈ P') : u w ∈ ψ.source ∧ ψ (u w) ∈ K := by
    have hpos : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
    have hlt : ‖w - z₀‖ < 3 * b / 2 := by simpa [dist_eq_norm] using hw.1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos (by positivity : 0 < 3 * b / 8))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine hall k w ?_ hlt.le
    rw [lt_div_iff₀ (by positivity)] at hk
    have h : 3 * b / 8 / 2 ^ k = (1 / 2) ^ k * (3 * b / 8) := by rw [one_div_pow]; ring
    rw [h]
    exact hk.le
  have hP'P : P' ⊆ P := sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hP'T : P' ⊆ T := fun w hw ↦ ⟨hP'P hw, (hP'S w hw).1⟩
  -- Removal of the singularity in the chart.
  have henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ g z 1‖ ^ 2) (ball z₀ (3 * b / 2)) := by
    refine (IntegrableOn.congr_set_ae ?_ (sdiff_null_ae_eq_self (measure_singleton z₀)).symm)
    refine ((harea.mono_set hP'P).const_mul ct⁻¹).mono'
      ((measurable_fderiv_apply_const ℝ g 1).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_ball.sdiff isClosed_singleton).measurableSet]
      with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hct]
    linarith [hgK z (hP'T hz) (hP'S z hz).2]
  obtain ⟨y, hyK, hlim, -⟩ := ω₀.exists_continuousOn_update_of_finite_energy (J₀ := J₀) hg hct
    (by positivity : 0 < 3 * b / 2) ψ.open_target (hJ'.of_le (by simp)) hK hKW hJsq
    (hgT.mono hP'T) (fun z hz ↦ hCRg z (hP'T hz)) (fun z hz ↦ (hP'S z hz).2)
    (fun z hz v ↦ htameK _ (hP'S z hz).2 v) henergy
  refine ⟨ψ.symm y, ?_⟩
  have hcont : ContinuousAt ψ.symm y :=
    ψ.symm.contMDiffOn.continuousOn.continuousAt (ψ.open_target.mem_nhds (hKW hyK))
  refine (hcont.tendsto.comp hlim).congr' ?_
  filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ (by positivity :
    0 < 3 * b / 2)) _] with z hz
  exact ψ.left_inv (hP'S z hz).1

open Classical in
/-- **Smooth removal of a finite-area interior puncture.** A `C³` pseudoholomorphic map on a
punctured disc into a compact Hausdorff boundaryless symplectic manifold, for a smooth tame
almost complex structure, with finite symplectic area, has a limit `q` at the puncture. The
filling by `q` is smooth on the whole disc and satisfies the Cauchy–Riemann equation there. -/
theorem exists_contMDiffOn_update_of_finite_area [T2Space M]
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀})) :
    ∃ q, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      let F := Function.update u z₀ q
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (ball z₀ R) ∧
        ∀ z ∈ ball z₀ R, mfderiv 𝓘(ℝ, ℂ) I F z Complex.I =
          J (F z) (mfderiv 𝓘(ℝ, ℂ) I F z (1 : ℂ)) := by
  obtain ⟨q, hq⟩ := exists_tendsto_nhdsNE_of_finite_area hω hJ hR hu hCR harea
  exact ⟨q, hq, contMDiffOn_update_of_tendsto_of_finite_area hω hJ hR hu hCR harea hq⟩

end Limit

end JainFirst
