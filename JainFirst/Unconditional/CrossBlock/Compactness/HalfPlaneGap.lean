module

public import JainFirst.HolomorphicEnergyGap
import all JainFirst.HolomorphicEnergyGap

/-!
# Confined area gap for half-planes with Lagrangian boundary

Confined copy of `JainFirst.exists_pos_halfPlane_area_gap` (HolomorphicEnergyGap). The base proof covers the whole
compact target and the whole compact Lagrangian by chart patches and uses a Whitney embedding. Here the target and
the label carrier may be noncompact: the interior patches cover a compact set `K`, the boundary patches cover the
compact set `range i ∩ K` (the label is closed), the embedding `e` is given, and the curve takes values in `K`.
The uniform estimates are applied only at Hofer's first-exit point and at its foot on the real axis, both of which
are mapped into `K`.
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
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Confined copy of the private `exists_uniform_interior_estimate` of HolomorphicEnergyGap: the chart patches
cover the compact set `K`, and the estimate is stated at centres mapped into `K`. -/
private theorem exists_uniform_interior_estimate_confined (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r R : ℝ⦄, 0 < r → r < R → u z ∈ K →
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
  choose U Kc hU hpU hUψ hKc hKcψ hUK using fun p : M ↦ exists_chartBall (ψ p) (hψ p)
  choose δ hδ C hC hmv using
    fun p : M ↦ exists_chart_interior_energy_estimate hJ (ψ p) (hKc p) (hKcψ p) he
  have hcover : K ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ :=
    exists_uniform_chart_patches hemb hK hU hcover hδ hC
  refine ⟨η, hη, d, hd, B, hB, fun u z r R hr hrR huz hu hc huη hi hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb (u z) huz
  have huU : MapsTo u (ball z R) (U p) := huη.mono_right hp
  have hloc := hmv p hr hrR hu (huU.mono_right (hUψ p)) hc
    (fun w hw ↦ hUK p (huU (ball_subset_ball hrR.le hw))) hi (hsmall.trans_le hdδ)
  refine hloc.trans (mul_le_mul_of_nonneg_right hCB ?_)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ areaDensity_nonneg hJ ?_
  simpa only [mfderivWithin_univ] using hc w (ball_subset_ball hrR.le hw)

section Boundary

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {i : N → M} {hω : form.IsNondegenerate}

/-- Confined copy of the private `exists_uniform_boundary_estimate` of HolomorphicEnergyGap: the chart patches
cover the compact set `range i ∩ K` (the label is closed), and the estimate is stated at boundary centres mapped
into `K`. -/
private theorem exists_uniform_boundary_estimate_confined (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ η > 0, ∃ d > 0, ∃ B > 0, ∀ ⦃u : ℂ → M⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ w ∈ boundaryHalfPlane ∩ ball x R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
          J (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w, w.im = 0 → u w ∈ range i) → u x ∈ K →
      MapsTo u (boundaryHalfPlane ∩ ball x R) (e ⁻¹' ball (e (u x)) η) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < d →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  choose ψ hp hψ₀ hψL hψsmooth hstd using exists_lagrangianBoundaryChart hω hJ hL
  choose U Kc hU hpU hUψ hKc hKcψ hUK using fun p : N ↦ exists_chartBall (ψ p) (hp p)
  choose A hA hcomp using
    fun p : N ↦ exists_norm_fderivWithin_comp_le (ψ p) (hKc p) (hKcψ p) he
  have hmv (p : N) := exists_lagrangianBoundaryChart_meanValue hJ (ψ p) (hψL p) (hstd p)
    (hKc p) (hKcψ p)
  choose a b C δ ha hb hC' hδ hmv using hmv
  let C' p := A p ^ 2 * C p / Real.pi
  have hC'pos p : 0 < C' p :=
    div_pos (mul_pos (sq_pos_of_pos (hA p)) (hC' p)) Real.pi_pos
  have hcover : range i ∩ K ⊆ ⋃ p, U p := by
    rintro _ ⟨⟨p, rfl⟩, -⟩
    exact mem_iUnion.2 ⟨p, hpU p⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ := exists_uniform_chart_patches hemb
    (hK.inter_left hC) hU hcover hδ hC'pos
  refine ⟨η, hη, d, hd, B, hB,
    fun u x z r R ρ hx hz hρ hrR hballs hu hc huL hxK huη hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb _ ⟨huL x hx, hxK⟩
  have huU := huη.mono_right hp
  have huψ := huU.mono_right (hUψ p)
  have hK' : MapsTo (ψ p ∘ u) (boundaryHalfPlane ∩ ball x r) (Kc p) :=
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

/-- Confined copy of `JainFirst.exists_pos_halfPlane_area_gap`. A tame structure and a closed embedded Lagrangian
have a uniform positive area gap for nonconstant finite-area half-plane curves with boundary on the Lagrangian and
values in the compact set `K`. Neither the target nor the label carrier need be compact; the given embedding `e`
replaces the Whitney embedding. -/
theorem exists_pos_halfPlane_area_gap_confined (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u boundaryHalfPlane →
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      (∀ z, z.im = 0 → u z ∈ range i) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane →
      MapsTo u boundaryHalfPlane K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) boundaryHalfPlane) →
      ε ≤ ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z := by
  obtain ⟨η₁, hη₁, d₁, hd₁, B₁, hB₁, hmv₁⟩ :=
    exists_uniform_interior_estimate_confined hJ hemb he hK
  obtain ⟨η₂, hη₂, d₂, hd₂, B₂, hB₂, hmv₂⟩ :=
    exists_uniform_boundary_estimate_confined hJ hL hC hemb he hK
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  let ε := min (min d₁ d₂) ((c / 8) ^ 2 / B)
  refine ⟨ε, lt_min (lt_min hd₁ hd₂) (by positivity), fun u hu hCR huL hInt huK hnc ↦ ?_⟩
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
      have hmv := hmv₁ (by dsimp [ρ]; positivity : 0 < ρ) hρR (huK hy) (hu.mono hRH)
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
        (hu.mono inter_subset_left) (fun z hz ↦ hCR z hz.1) huL (huK hxHy.1) hηu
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

end JainFirst.Unconditional.CrossBlock.Confined
