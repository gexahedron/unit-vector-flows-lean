module

public import JainFirst.CompactnessG3cPunctureGradient
import all JainFirst.CompactnessG3cPunctureGradient
import JainFirst.CompactnessG3cBoundaryRemoval
import JainFirst.CompactnessG3cHalfAnnulus
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# Small-energy gradient bounds near a boundary puncture, confined to a compact region

Confined copies of the compact-target results of `JainFirst.CompactnessG3cPunctureGradient`
(package P3 of `research/agents/cross_block_bubbles/compactness/PLAN.md`). Neither the target `M`
nor the Lagrangian carrier `N` is assumed compact. Instead:

* the half-disc takes values in a compact set `K ⊆ M`;
* the Lagrangian `range i` is closed;
* a topological embedding `e` of `M` into a normed space, smooth as a map, is given; it replaces
  the Whitney embedding of the compact target.

The uniform constants are taken over `K` and over the compact set `range i ∩ K`, instead of over
`M` and `range i`. The proofs are those of the base module with these substitutions. The Euclidean
puncture limit needs an inner product on the ambient space; the given embedding is composed with a
linear isomorphism onto a Euclidean space for this (the base proof used a Euclidean Whitney
embedding).
-/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

section Global

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Confined copy of the private `exists_uniform_interior_estimate` of
`CompactnessG3cPunctureGradient`: the uniform constants are taken over a compact set `K`, and the
estimate is applied at centres with value in `K`. -/
private theorem exists_uniform_interior_estimate_confined (hJ : form.Tames J)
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
  choose U Q hU hpU hUψ hQ hQψ hUQ using fun p : M ↦ exists_chartBall (ψ p) (hψ p)
  choose δ hδ C hC hmv using
    fun p : M ↦ exists_chart_interior_energy_estimate hJ (ψ p) (hQ p) (hQψ p) he
  have hcover : K ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ :=
    exists_uniform_chart_patches hemb hK hU hcover hδ hC
  refine ⟨η, hη, d, hd, B, hB, fun u z r R hr hrR hu hc huK huη hi hsmall ↦ ?_⟩
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb (u z) huK
  have huU : MapsTo u (ball z R) (U p) := huη.mono_right hp
  have hloc := hmv p hr hrR hu (huU.mono_right (hUψ p)) hc
    (fun w hw ↦ hUQ p (huU (ball_subset_ball hrR.le hw))) hi (hsmall.trans_le hdδ)
  refine hloc.trans (mul_le_mul_of_nonneg_right hCB ?_)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ areaDensity_nonneg hJ ?_
  simpa only [mfderivWithin_univ] using hc w (ball_subset_ball hrR.le hw)

/-- Confined form of `JainFirst.exists_boundaryAmbient_deriv_sq_le_areaDensity`: tameness bounds
the squared Euclidean derivative of a half-disc solution by its symplectic area density, uniformly
at every point where the map takes a value in the compact set `K`. -/
theorem exists_boundaryAmbient_deriv_sq_le_areaDensity_confined (hJ : form.Tames J)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ D > 0, ∀ ⦃u : ℂ → M⦄ ⦃O : Set ℂ⦄, IsOpen O →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ boundaryHalfPlane ∩ O,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
      ∀ z ∈ boundaryHalfPlane ∩ O, u z ∈ K →
        ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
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
  choose U Q hU hpU hUψ hQ hQψ hUQ using fun p : M ↦ exists_chartBall (ψ p) (hψ p)
  choose B hB hcomp using
    fun p : M ↦ exists_norm_fderivWithin_comp_le (ψ p) (hQ p) (hQψ p) he
  choose a b ha hb hcmp using fun p : M ↦ exists_boundaryChart_energy_bounds hJ (ψ p)
    (hQ p) (hQψ p)
  let J' (p : M) := J.chartPushforward (ψ p).toOpenPartialHomeomorph
  have hJ' (p : M) : ContDiffOn ℝ ∞ (J' p) (ψ p).target :=
    J.contDiffOn_chartPushforward (ψ p).contMDiffOn (ψ p).symm.contMDiffOn
  choose c hc using fun p : M ↦
    (hQ p).exists_bound_of_continuousOn ((hJ' p).continuousOn.mono (hQψ p))
  let C (p : M) := (B p * (1 + |c p|)) ^ 2 / a p
  have hC (p : M) : 0 < C p := by
    have hBp := hB p
    exact div_pos (by positivity) (ha p)
  have hcover : K ⊆ ⋃ p, U p := fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩
  obtain ⟨η, hη, d, hd, D, hD, hLeb⟩ :=
    exists_uniform_chart_patches hemb hK hU hcover
      (δ := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hC
  refine ⟨D, hD, fun u O hO hu hCR z hz huz ↦ ?_⟩
  obtain ⟨p, hp, -, hCD⟩ := hLeb (u z) huz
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
  have hzQ := hUQ p hzU
  have hop := L.norm_le_of_apply_I_eq (htr z hzS).1
    ((hc p _ hzQ).trans (le_abs_self _)) le_rfl
  have harea : a p * ‖L 1‖ ^ 2 ≤ boundaryAreaDensity form u boundaryHalfPlane z := by
    rw [show boundaryAreaDensity form u boundaryHalfPlane z = boundaryAreaDensity form u S z
      by simp only [boundaryAreaDensity, hdeq z hzS], (htr z hzS).2, (htr z hzS).1]
    exact (hcmp p _ hzQ _).1
  have hcomp' := hcomp p hS ((hu.mono hs).of_le (by norm_num)) hmS z hzS hzQ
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
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {i : N → M} {hω : form.IsNondegenerate}

/-- Confined copy of the private `exists_uniform_boundary_estimate` of
`CompactnessG3cPunctureGradient`: the Lebesgue number is taken over the compact set `range i ∩ K`
of a closed Lagrangian, and the estimate is applied at boundary centres with value in `K`. -/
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
      (∀ w ∈ ball x R, w.im = 0 → u w ∈ range i) →
      u x ∈ K →
      MapsTo u (boundaryHalfPlane ∩ ball x R) (e ⁻¹' ball (e (u x)) η) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < d →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  choose ψ hp hψ₀ hψL hψsmooth hstd using exists_lagrangianBoundaryChart hω hJ hL
  choose U Q hU hpU hUψ hQ hQψ hUQ using fun p : N ↦ exists_chartBall (ψ p) (hp p)
  choose A hA hcomp using fun p : N ↦ exists_norm_fderivWithin_comp_le (ψ p) (hQ p) (hQψ p) he
  have hmv (p : N) := exists_lagrangianBoundaryChart_meanValue hJ (ψ p) (hψL p) (hstd p)
    (hQ p) (hQψ p)
  choose a b C δ ha hb hCp hδ hmv using hmv
  let C' p := A p ^ 2 * C p / Real.pi
  have hC' p : 0 < C' p :=
    div_pos (mul_pos (sq_pos_of_pos (hA p)) (hCp p)) Real.pi_pos
  have hcover : range i ∩ K ⊆ ⋃ p, U p := by
    rintro _ ⟨⟨p, rfl⟩, -⟩
    exact mem_iUnion.2 ⟨p, hpU p⟩
  obtain ⟨η, hη, d, hd, B, hB, hLeb⟩ := exists_uniform_chart_patches hemb
    (hK.inter_left hC) hU hcover hδ hC'
  refine ⟨η, hη, d, hd, B, hB,
    fun u x z r R ρ hx hz hρ hrR hballs hu hc huL huxK huη hsmall ↦ ?_⟩
  have hz' : z ∈ ball x r := hballs (mem_ball_self hρ)
  have hR : 0 < R := (nonempty_ball.mp ⟨z, hz'⟩).trans hrR
  obtain ⟨p, hp, hdδ, hCB⟩ := hLeb _ ⟨huL x (mem_ball_self hR) hx, huxK⟩
  have huU := huη.mono_right hp
  have huψ := huU.mono_right (hUψ p)
  have hQ' : MapsTo (ψ p ∘ u) (boundaryHalfPlane ∩ ball x r) (Q p) :=
    fun w hw ↦ hUQ p (huU ⟨hw.1, ball_subset_ball hrR.le hw.2⟩)
  let A₀ := ∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w
  have hmv' := (hmv p hx hz hρ hrR hballs hu huψ hc
    (fun w hb hw ↦ huL w (ball_subset_ball hrR.le hb) hw) hQ').2.2
    (hsmall.trans_le hdδ) |>.2
  have hzR : z ∈ ball x R := ball_subset_ball hrR.le hz'
  have huniq : UniqueDiffOn ℝ (boundaryHalfPlane ∩ ball x R) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have h := hcomp p huniq (hu.of_le (by norm_num)) huψ z ⟨hz, hzR⟩ (hQ' ⟨hz, hz'⟩)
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

/-- Confined form of `JainFirst.exists_boundaryPuncture_ambient_gradient_bound`. For a closed
Lagrangian and half-discs with values in a compact set `K`, a sufficiently small area in a
half-disc of radius twice the distance to the puncture bounds the square of the full derivative,
multiplied by the squared distance. The derivative is measured in the given embedding `e`. -/
theorem exists_boundaryPuncture_ambient_gradient_bound_confined (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i)) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → M⦄ ⦃x₀ : ℂ⦄ ⦃R : ℝ⦄,
      x₀.im = 0 →
      let O := ball x₀ R \ {x₀}
      let S := boundaryHalfPlane ∩ O
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S →
      (∀ w ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
        J (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w ∈ O, w.im = 0 → u w ∈ range i) →
      MapsTo u S K →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
        (boundaryHalfPlane ∩ ball x₀ R) →
      ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ (R / 2) \ {x₀}),
        let d := dist z x₀
        let area := ∫ w in boundaryHalfPlane ∩ ball x₀ (2 * d),
          boundaryAreaDensity form u boundaryHalfPlane w
        area < δ →
        d ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤ C * area := by
  obtain ⟨η₁, hη₁, d₁, hd₁, B₁, hB₁, hmv₁⟩ :=
    exists_uniform_interior_estimate_confined hJ hemb he hK
  obtain ⟨η₂, hη₂, d₂, hd₂, B₂, hB₂, hmv₂⟩ :=
    exists_uniform_boundary_estimate_confined hJ hL hC hemb he hK
  let c := min η₁ η₂ / 8
  let B := max B₁ B₂
  have hc : 0 < c := div_pos (lt_min hη₁ hη₂) (by norm_num)
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  let δ := min (min d₁ d₂) ((c / 8) ^ 2 / B)
  refine ⟨δ, lt_min (lt_min hd₁ hd₂) (by positivity), 1024 * B, by positivity, ?_⟩
  intro u x₀ R _ O S hu hCR huL huK hInt z hz d area hsmall
  let f := e ∘ u
  let a := boundaryAreaDensity form u boundaryHalfPlane
  let T := boundaryHalfPlane ∩ ball x₀ (2 * d)
  have hd : 0 < d := dist_pos.mpr hz.2.2
  have hdR : 2 * d < R := by have := mem_ball.mp hz.2.1; dsimp [d]; linarith
  have hT : T ⊆ boundaryHalfPlane ∩ ball x₀ R :=
    inter_subset_inter_right _ (ball_subset_ball hdR.le)
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hKO : boundaryHalfPlane ∩ closedBall z (d / 2) ⊆ O := by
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
  have hmono {P : Set ℂ} (hP : P ⊆ T) : ∫ w in P, a w ≤ area :=
    setIntegral_mono_set (hInt.mono_set hT) ha (Eventually.of_forall hP)
  have harea : 0 ≤ area := integral_nonneg_of_ae ha
  by_cases hfz : ‖fderivWithin ℝ f boundaryHalfPlane z‖ = 0
  · change d ^ 2 * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ^ 2 ≤ _
    simpa [hfz] using mul_nonneg (show 0 ≤ 1024 * B by positivity) harea
  obtain ⟨y, hy, r, hr, hrK, hmin, hclose⟩ := exists_weighted_derivative_scale
    hO hf hz.1 (half_pos hd) hc hKO (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfz))
  have hQT : boundaryHalfPlane ∩ closedBall y r ⊆ T := by
    intro w hw
    have h := mem_closedBall.mp (hrK hw).2
    have hdist := dist_triangle w z x₀
    change dist w z ≤ d / 2 at h
    change dist w x₀ ≤ dist w z + d at hdist
    exact ⟨hw.1, mem_ball.2 (by linarith)⟩
  have hQS : boundaryHalfPlane ∩ closedBall y r ⊆ S := fun w hw ↦ ⟨hw.1, hKO (hrK hw)⟩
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
        (huK (hQS ⟨hy.1, mem_closedBall_self hr.le⟩))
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
        (fun z hz hz₀ ↦ huL z ((hQS (hreg ⟨hz₀.ge, hz⟩)).2) hz₀) (huK (hQS hxHy)) hηu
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

/-- Confined form of `JainFirst.eventually_boundaryPuncture_mem_lagrangianNeighborhood`. For a
finite-area punctured half-disc with values in a compact set `K` and boundary on a closed
Lagrangian, every open set containing `range i ∩ K` contains the image of a sufficiently small
punctured half-disc. -/
theorem eventually_boundaryPuncture_mem_lagrangianNeighborhood_confined (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {u : ℂ → M} {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K)
    {U : Set M} (hU : IsOpen U) (hLU : range i ∩ K ⊆ U) :
    ∀ᶠ z in 𝓝[boundaryHalfPlane \ {x₀}] x₀, u z ∈ U := by
  obtain ⟨δ, hδ, C, -, hgrad⟩ :=
    exists_boundaryPuncture_ambient_gradient_bound_confined hJ hL hC hemb he hK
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
    simpa only [← dist_eq_norm, mul_pow] using hgrad hx₀ hu hCR huL huK henergy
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
  obtain ⟨V, hV, hVU⟩ := hemb.isInducing.isOpen_iff.mp hU
  have hcomp : IsCompact (e '' (range i ∩ K)) :=
    (hK.inter_left hC).image he.continuous
  have hcover : e '' (range i ∩ K) ⊆ ⋃ _ : Unit, V := by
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
  have hO (w : ℂ) (hw : dist w x₀ ∈ Ioo 0 R) : w ∈ ball x₀ R \ {x₀} := by
    refine ⟨mem_ball.2 hw.2, ?_⟩
    intro heq
    have hne : w = x₀ := heq
    rw [hne, dist_self] at hw
    exact lt_irrefl _ hw.1
  have hB (r : ℝ) (hr : r ∈ Ioo 0 R) : IsBounded (f '' (H₀ ∩ sphere x₀ r)) :=
    (hK.image he.continuous).isBounded.subset
      (image_subset_iff.2 fun z hz ↦ mem_image_of_mem e (huK ⟨hz.1, hO z (by
        rw [mem_sphere.1 hz.2]; exact hr)⟩))
  filter_upwards [self_mem_nhdsWithin, hdist.eventually (Ioo_mem_nhdsGT hR),
    (hdiam.comp hdist).eventually (gt_mem_nhds hη)] with z hz hrad hosc
  let w := x₀ + ((dist z x₀ : ℝ) : ℂ)
  have hwim : w.im = 0 := by simp [w, hx₀]
  have hwd : dist w x₀ = dist z x₀ := by
    rw [dist_eq_norm]
    simp [w, abs_of_pos hrad.1]
  have hw : w ∈ H₀ ∩ sphere x₀ (dist z x₀) := ⟨hwim.ge, mem_sphere.2 hwd⟩
  have hwO : w ∈ ball x₀ R \ {x₀} := hO w (by rw [hwd]; exact hrad)
  have hwL : u w ∈ range i := huL _ hwO hwim
  have hwK : u w ∈ K := huK ⟨hwim.ge, hwO⟩
  obtain ⟨_, hball⟩ := hLeb (f w) (mem_image_of_mem e ⟨hwL, hwK⟩)
  have hfz : f z ∈ ball (f w) η := mem_ball.2
    ((dist_le_diam_of_mem (hB _ hrad) (mem_image_of_mem f ⟨hz.1, mem_sphere.2 rfl⟩)
      (mem_image_of_mem f hw)).trans_lt hosc)
  have hpre : u z ∈ e ⁻¹' V := hball hfz
  rwa [hVU] at hpre

/-- Confined form of `JainFirst.exists_continuousOn_update_lagrangian_boundary_of_areaEuler`:
continuous removal of a boundary puncture of a half-disc with values in a compact set `K` and
boundary on a closed Lagrangian, conditional on a radial differential inequality for the area.
The limit lies on the Lagrangian and in `K`. The given embedding `e` (into a finite-dimensional
space) replaces the Whitney embedding of the compact target. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_areaEuler_confined
    (hJ : form.Tames J) (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {u : ℂ → M} {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K)
    (hEuler : ∃ r ∈ Ioc 0 R, ∃ α > 0,
      let E (t : ℝ) := ∫ z in boundaryHalfPlane ∩ ball x₀ t,
        boundaryAreaDensity form u boundaryHalfPlane z
      ∀ t ∈ Ioo 0 r, α * E t ≤ t * deriv E t) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧ q ∈ K := by
  classical
  -- The Euclidean form of the given embedding replaces the Whitney embedding of the base proof.
  let V := EuclideanSpace ℝ (Fin (finrank ℝ W))
  let A : W ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V, finrank_euclideanSpace])
  let e' : M → V := A ∘ e
  have hemb' : IsEmbedding e' := A.toHomeomorph.isEmbedding.comp hemb
  have he' : ContMDiff I 𝓘(ℝ, V) ∞ e' := A.contDiff.contMDiff.comp he
  obtain ⟨δ, hδ, Cg, hCg, hgrad⟩ :=
    exists_boundaryPuncture_ambient_gradient_bound_confined hJ hL hC hemb' he' hK
  obtain ⟨r, hr, α, hα, hE⟩ := hEuler
  let S := boundaryHalfPlane ∩ (ball x₀ r \ {x₀})
  have hball : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hr.2
  have hsub : S ⊆ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}) :=
    inter_subset_inter_right _ (sdiff_subset_sdiff_left hball)
  have hf : ContDiffOn ℝ 1 (e' ∘ u) S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he'.of_le (by simp)).comp_contMDiffOn ((hu.mono hsub).of_le (by norm_num)))
  have hgrad' := hgrad hx₀ (hu.mono hsub) (fun z hz ↦ hCR z (hsub hz))
    (fun z hz hiz ↦ huL z ⟨hball hz.1, hz.2⟩ hiz) (huK.mono_left hsub)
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
  obtain ⟨y, hy⟩ := exists_tendsto_boundaryPuncture_of_energy_euler hx₀ hr.1 hα hCg.le hδ hf
    (fun t ht ↦ ⟨hEa t ht, hE t ht⟩) (fun z hz hsmall ↦ by
      simpa only [E, dist_eq_norm, boundaryHalfPlane] using hgrad' z hz (by
        simpa only [E, dist_eq_norm] using hsmall))
  let ray (s : ℝ) := x₀ + (s : ℂ)
  have hray : Tendsto ray (𝓝[>] 0) (𝓝[boundaryHalfPlane \ {x₀}] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous ray).tendsto' 0 x₀ (by simp [ray])), ?_⟩
    exact eventually_mem_nhdsWithin.mono fun s hs ↦
      ⟨by simp [ray, boundaryHalfPlane, hx₀], by simpa [ray] using (mem_Ioi.1 hs).ne'⟩
  have hKe : IsCompact (e' '' (range i ∩ K)) := (hK.inter_left hC).image he'.continuous
  have hyL : y ∈ e' '' (range i ∩ K) := hKe.isClosed.mem_of_tendsto (hy.comp hray) (by
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    have hsO : ray s ∈ ball x₀ R \ {x₀} := by
      refine ⟨?_, ?_⟩
      · simpa [ray, mem_ball, dist_eq_norm, abs_of_pos hs.1] using hs.2
      · simpa [ray] using hs.1.ne'
    exact mem_image_of_mem e' ⟨huL _ hsO (by simp [ray, hx₀]),
      huK ⟨by simp [ray, boundaryHalfPlane, hx₀], hsO⟩⟩)
  obtain ⟨q, ⟨hq, hqK⟩, rfl⟩ := hyL
  have hlim : Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) := by
    rw [hemb'.isInducing.nhds_eq_comap, tendsto_comap_iff]
    exact hy
  refine ⟨q, hq, hlim, continuousOn_update_iff.2 ⟨?_, ?_⟩, hqK⟩
  · rw [inter_sdiff_assoc]
    exact hu.continuousOn
  · intro _
    exact hlim.mono_left (nhdsWithin_mono _ fun _ hz ↦ ⟨hz.1.1, hz.2⟩)

end Boundary

end Global

end JainFirst.Unconditional.CrossBlock.Confined
