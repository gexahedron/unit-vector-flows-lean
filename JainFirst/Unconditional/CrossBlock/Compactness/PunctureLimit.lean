module

public import JainFirst.CompactnessPunctureLimit
import all JainFirst.CompactnessPunctureLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Hofer
import Mathlib.Analysis.InnerProductSpace.ProdL2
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
# Confined removal of a finite-area interior puncture

Package P2 of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). This is the copy of
`JainFirst/CompactnessPunctureLimit.lean` for a target `M` which need not be compact. The
map takes its values in a compact set `K ⊆ M`, and a smooth topological embedding `e` of `M`
in a real normed space is given in place of the Whitney embedding of a compact manifold.

The changes to the compact-target proof are:

* the uniform mean-value estimate covers `K` instead of `M`, and is applied at a centre in `K`;
* the uniform separation of a compact part of a chart from the complement of the chart ball is
  stated for points of `K`;
* the cluster point of the map at the puncture is taken in `K`, and so is the limit.

Every private helper of the base file that does not use compactness is reused through
`import all`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Topology Real

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section Global

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Confined copy of `puncture_uniform_interior_estimate`: the chart patches cover the compact
set `K`, and the estimate is applied at a centre whose image lies in `K`. -/
private theorem puncture_uniform_interior_estimate_confined (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        J (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      u z ∈ K →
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
  choose U K' hU hpU hUψ hK' hKψ hUK using fun p : M ↦ puncture_exists_chartBall (ψ p) (hψ p)
  choose δ hδ C hC hmv using
    fun p : M ↦ puncture_chart_interior_energy_estimate hJ (ψ p) (hK' p) (hKψ p) he
  have hcover : K ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ :=
    puncture_uniform_chart_patches hemb hK hU hcover hδ hC
  refine ⟨η, hη, d, hd, B, hB, fun u z r R hr hrR hu hc huzK huη hi hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb (u z) huzK
  have huU : MapsTo u (ball z R) (U p) := huη.mono_right hp
  have hloc := hmv p hr hrR hu (huU.mono_right (hUψ p)) hc
    (fun w hw ↦ hUK p (huU (ball_subset_ball hrR.le hw))) hi (hsmall.trans_le hdδ)
  refine hloc.trans (mul_le_mul_of_nonneg_right hCB ?_)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ puncture_areaDensity_nonneg hJ ?_
  simpa only [mfderivWithin_univ] using hc w (ball_subset_ball hrR.le hw)

end Global

/-- Confined copy of `puncture_exists_dist_lt_mem`: a continuous injection separates the points
of `C ∩ K`, for a closed `C` and a compact `K`, from the points of `K` outside an open
neighbourhood `O` of `C` by a uniform distance. -/
private theorem puncture_exists_dist_lt_mem_confined {M F : Type*} [TopologicalSpace M]
    [MetricSpace F] {e : M → F} (he : Continuous e) (hinj : Injective e) {C O K : Set M}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) (hK : IsCompact K) :
    ∃ τ > 0, ∀ x ∈ C ∩ K, ∀ y ∈ K, dist (e y) (e x) < τ → y ∈ O := by
  have hs : IsCompact (e '' (C ∩ K)) := (hK.inter_left hC).image he
  have ht : IsOpen (e '' (K \ O))ᶜ :=
    ((hK.diff hO).image he).isClosed.isOpen_compl
  have hst : e '' (C ∩ K) ⊆ (e '' (K \ O))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy.2 (hinj hyx ▸ hCO hx.1)
  obtain ⟨τ, hτ, hsub⟩ := hs.exists_thickening_subset_open ht hst
  refine ⟨τ, hτ, fun x hx y hyK hy ↦ ?_⟩
  by_contra hyO
  exact hsub (mem_thickening_iff.2 ⟨e x, mem_image_of_mem e hx, hy⟩) ⟨y, ⟨hyK, hyO⟩, rfl⟩

section Limit

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Confined copy of `puncture_tendsto_norm_mul_norm_fderiv`: in a smooth embedding, the
derivative of a finite-area pseudoholomorphic punctured disc with values in a compact set
decays faster than the inverse distance to the puncture. -/
private theorem puncture_tendsto_norm_mul_norm_fderiv_confined (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K) :
    Tendsto (fun z ↦ ‖z - z₀‖ * ‖fderiv ℝ (e ∘ u) z‖) (𝓝[≠] z₀) (𝓝 0) := by
  obtain ⟨η, hη, d, hd, B, hB, hmv⟩ := puncture_uniform_interior_estimate_confined hJ hemb he hK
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
    have huyK : u y ∈ K := huK (hballP (mem_ball_self hr))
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
      (fun w hw ↦ hCR w (hballP hw)) huyK huη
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

/-- **Existence of the puncture limit, confined.** A `C³` pseudoholomorphic map on a punctured
disc into a Hausdorff boundaryless symplectic manifold, for a smooth tame almost complex
structure, with finite symplectic area and values in a compact set `K`, has a limit at the
puncture, and the limit lies in `K`. A smooth topological embedding of the target in a real
normed space replaces the Whitney embedding of the compact-target theorem
`exists_tendsto_nhdsNE_of_finite_area`. -/
theorem exists_tendsto_nhdsNE_of_finite_area_confined [T2Space M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
  let P := ball z₀ R \ {z₀}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hPnhds : P ∈ 𝓝[≠] z₀ := sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ hR) _
  have hevK : ∀ᶠ z in 𝓝[≠] z₀, u z ∈ K := Filter.mem_of_superset hPnhds huK
  let f := e ∘ u
  have hf : ContDiffOn ℝ 3 f P :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn hu)
  have hdiffev : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℝ f z := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds z₀ hR)]
      with z hz hzR
    exact (hf.contDiffAt (hP.mem_nhds ⟨hzR, hz⟩)).differentiableAt (by norm_num)
  have hA := puncture_tendsto_norm_mul_norm_fderiv_confined hJ hemb he hK hR hu hCR harea huK
  have ha (z : ℂ) (hz : z ∈ P) : 0 ≤ boundaryAreaDensity form u univ z :=
    puncture_areaDensity_nonneg hJ (by simpa only [mfderivWithin_univ] using hCR z hz)
  -- A cluster point of `u` at the puncture, in `K`, and a Darboux chart there.
  obtain ⟨q, -, hq⟩ := hK.exists_mapClusterPt (f := 𝓝[≠] z₀) (u := u)
    (le_principal_iff.2 hevK)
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
  let Kc := closedBall (0 : V) (ρ / 2)
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hKW : Kc ⊆ ψ.target := (closedBall_subset_ball (by linarith)).trans hρW
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hJsq (y : V) (hy : y ∈ Kc) (w : V) : J' y (J' y w) = -w := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKW hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKW hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKW hy)) w
  obtain ⟨ct, _, hct, _, hbound⟩ := exists_boundaryChart_energy_bounds hJ ψ hKc hKW
  have htameK (y : V) (hy : y ∈ Kc) (w : V) : ct * ‖w‖ ^ 2 ≤ ω₀ w (J' y w) := by
    have h₁ := (hbound _ hy w).1
    rwa [hωchart _ (hKW hy)] at h₁
  obtain ⟨Mb, hMb⟩ := hKc.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKW)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_closedBall_self (by positivity)))
  obtain ⟨δN, hδN, hneck⟩ := ω₀.exists_pos_forall_norm_sub_le_annulus (J₀ := J₀) hg
    ψ.open_target (hJ'.of_le (by simp)) hKc hKW hJsq
  -- Points of `K` close to the compact part `Cs` of the chart lie in the chart ball `Os`.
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
  have hOsK (x : M) (hx : x ∈ Os) : x ∈ ψ.source ∧ ψ x ∈ Kc :=
    ⟨hx.1, ball_subset_closedBall hx.2⟩
  obtain ⟨τ, hτ, hconv⟩ :=
    puncture_exists_dist_lt_mem_confined hemb.continuous hemb.injective hCs hOs hCsOs hK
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
  have hgK (z : ℂ) (hz : z ∈ T) (hzK : g z ∈ Kc) :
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
  have hz₁K : u z₁ ∈ K := huK (hmemP z₁ hb (by linarith))
  -- The bootstrap: every annulus `3b/2⁻ᵏ/8 ≤ |w - z₀| ≤ 3b/2` stays in the chart.
  let S : ℝ → Prop := fun r ↦ ∀ w : ℂ, r ≤ ‖w - z₀‖ → ‖w - z₀‖ ≤ 3 * b / 2 →
    u w ∈ ψ.source ∧ ψ (u w) ∈ Kc
  have hbase : S (3 * b / 8) := fun w h₁ h₂ ↦ hOsK _ (hconv _ ⟨hz₁Cs, hz₁K⟩ _
    (huK (hmemP w (by linarith) h₂))
    (hsmall (3 * b / 8) (by positivity) (by linarith) w z₁ h₁ (by linarith) (by linarith)
      (by linarith)))
  have hstep (r : ℝ) (hr : 0 < r) (hrb : r ≤ 3 * b / 8) (hS : S r) : S (r / 2) := by
    intro w h₁ h₂
    by_cases hw : r ≤ ‖w - z₀‖
    · exact hS w hw h₂
    push Not at hw
    let Ann := {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ 3 * b / 2}
    have hAT : Ann ⊆ T := fun z hz ↦ ⟨hmemP z (hr.trans_le hz.1) hz.2, (hS z hz.1 hz.2).1⟩
    have hAK (z : ℂ) (hz : z ∈ Ann) : g z ∈ Kc := (hS z hz.1 hz.2).2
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
    have hw₂K : u w₂ ∈ K := huK (hmemP w₂ (by rw [hw₂]; positivity) (by rw [hw₂]; linarith))
    exact hOsK _ (hconv _ ⟨hw₂Cs, hw₂K⟩ _ (huK (hmemP w (by linarith) h₂))
      (hsmall (r / 2) (by positivity) (by linarith) w w₂ h₁
        (by linarith) (by rw [hw₂]; linarith) (by rw [hw₂]; linarith)))
  have hall (k : ℕ) : S (3 * b / 8 / 2 ^ k) := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have h := hstep _ (by positivity)
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) ih
      rwa [div_div, ← pow_succ] at h
  let P' := ball z₀ (3 * b / 2) \ {z₀}
  have hP'S (w : ℂ) (hw : w ∈ P') : u w ∈ ψ.source ∧ ψ (u w) ∈ Kc := by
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
    (by positivity : 0 < 3 * b / 2) ψ.open_target (hJ'.of_le (by simp)) hKc hKW hJsq
    (hgT.mono hP'T) (fun z hz ↦ hCRg z (hP'T hz)) (fun z hz ↦ (hP'S z hz).2)
    (fun z hz v ↦ htameK _ (hP'S z hz).2 v) henergy
  have hcont : ContinuousAt ψ.symm y :=
    ψ.symm.contMDiffOn.continuousOn.continuousAt (ψ.open_target.mem_nhds (hKW hyK))
  have hlimu : Tendsto u (𝓝[≠] z₀) (𝓝 (ψ.symm y)) := by
    refine (hcont.tendsto.comp hlim).congr' ?_
    filter_upwards [sdiff_mem_nhdsWithin_compl (ball_mem_nhds z₀ (by positivity :
      0 < 3 * b / 2)) _] with z hz
    exact ψ.left_inv (hP'S z hz).1
  exact ⟨ψ.symm y, hK.isClosed.mem_of_tendsto hlimu hevK, hlimu⟩

open Classical in
/-- **Smooth removal of a finite-area interior puncture, confined.** A `C³` pseudoholomorphic
map on a punctured disc into a Hausdorff boundaryless symplectic manifold, for a smooth tame
almost complex structure, with finite symplectic area and values in a compact set `K`, has a
limit `q ∈ K` at the puncture. The filling by `q` is smooth on the whole disc and satisfies the
Cauchy–Riemann equation there. This is `exists_contMDiffOn_update_of_finite_area` with the
compactness of the target replaced by a compact `K` containing the values and a given smooth
topological embedding `e` of the target in a real normed space. -/
theorem exists_contMDiffOn_update_of_finite_area_confined [T2Space M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv 𝓘(ℝ, ℂ) I u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      let F := Function.update u z₀ q
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F (ball z₀ R) ∧
        ∀ z ∈ ball z₀ R, mfderiv 𝓘(ℝ, ℂ) I F z Complex.I =
          J (F z) (mfderiv 𝓘(ℝ, ℂ) I F z (1 : ℂ)) := by
  obtain ⟨q, hqK, hq⟩ :=
    exists_tendsto_nhdsNE_of_finite_area_confined hemb he hK hω hJ hR hu hCR harea huK
  exact ⟨q, hqK, hq, contMDiffOn_update_of_tendsto_of_finite_area hω hJ hR hu hCR harea hq⟩

end Limit

end JainFirst.Unconditional.CrossBlock.Confined
