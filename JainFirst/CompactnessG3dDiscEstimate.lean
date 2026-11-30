module

public import JainFirst.CompactnessG3dHalfPlane
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Uniform small-area estimates on the closed disc

Rotations of one Cayley transform give uniformly controlled coordinates at every point
of the closed disc. In these coordinates the area of a test half-plane ball agrees with
the area of its image, and the real differential changes by a bounded conformal factor.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "𝔻" => closedBall (0 : ℂ) 1

private def rotatedCayley (a z : ℂ) : ℂ := a * ((z - I) / (z + I))

private theorem hasDerivAt_rotatedCayley (a : ℂ) {z : ℂ} (hz : 0 ≤ z.im) :
    HasDerivAt (rotatedCayley a) (a * (2 * I) / (z + I) ^ 2) z := by
  have hd := (((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I)
    (add_I_ne_zero_of_im_nonneg hz)).const_mul a
  convert hd using 1
  · rfl
  · simp only [id_eq, one_mul, mul_one]
    ring

private theorem norm_add_I_ge_one {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ := by
  have hi : 0 ≤ (z + I).im := by rw [add_im, I_im]; linarith
  have h : 1 ≤ |(z + I).im| := by rw [abs_of_nonneg hi, add_im, I_im]; linarith
  exact h.trans (abs_im_le_norm (z + I))

private theorem dist_rotatedCayley_le {a w z : ℂ} (ha : ‖a‖ = 1)
    (hw : 0 ≤ w.im) (hz : 0 ≤ z.im) :
    dist (rotatedCayley a w) (rotatedCayley a z) ≤ 2 * dist w z := by
  have h : rotatedCayley a w - rotatedCayley a z =
      a * ((2 * I) * (w - z)) / ((w + I) * (z + I)) := by
    unfold rotatedCayley
    field_simp [add_I_ne_zero_of_im_nonneg hw, add_I_ne_zero_of_im_nonneg hz]
    ring
  rw [dist_eq_norm, dist_eq_norm, h, norm_div]
  simp only [norm_mul, ha, one_mul, norm_I, mul_one, Complex.norm_two]
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (norm_add_I_ge_one hw) (norm_add_I_ge_one hz))

private theorem exists_rotatedCayley_center {z : ℂ} (hz : z ∈ 𝔻) :
    ∃ (a w : ℂ), ‖a‖ = 1 ∧ 0 ≤ w.im ∧ ‖w + I‖ ≤ 2 ∧ rotatedCayley a w = z := by
  let s := ‖z‖
  have hs : 0 ≤ s := norm_nonneg z
  have hs₁ : s ≤ 1 := mem_closedBall_zero_iff.1 hz
  let t := (1 - s) / (1 + s)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.2 hs₁) (by positivity)
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  let w : ℂ := (t : ℂ) * I
  have hwi : w.im = t := by simp [w]
  have hw : 0 ≤ w.im := hwi.symm ▸ ht
  have hwn : ‖w + I‖ ≤ 2 := by
    rw [show w + I = ((t + 1 : ℝ) : ℂ) * I by push_cast; dsimp [w]; ring,
      norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    linarith
  have hrat : (w - I) / (w + I) = -(s : ℂ) := by
    apply (div_eq_iff (add_I_ne_zero_of_im_nonneg hw)).2
    change ((t : ℂ) * I - I) = -(s : ℂ) * ((t : ℂ) * I + I)
    have htz : t * (1 + s) = 1 - s := div_mul_cancel₀ _ (by positivity)
    have htz' : (t : ℂ) * (1 + (s : ℂ)) = 1 - (s : ℂ) := by exact_mod_cast htz
    linear_combination I * htz'
  by_cases hz₀ : z = 0
  · refine ⟨1, w, norm_one, hw, hwn, ?_⟩
    simp [rotatedCayley, hrat, s, hz₀]
  · have hs₀ : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀)
    refine ⟨-z / (s : ℂ), w, ?_, hw, hwn, ?_⟩
    · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs,
        ← show s = ‖z‖ from rfl]
      exact div_self (norm_ne_zero_iff.mpr hz₀)
    · rw [rotatedCayley, hrat]
      field_simp [hs₀]

variable {E H M W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fderivWithin_comp_complex_mul {f : ℂ → W} {g : ℂ → ℂ} {S T : Set ℂ}
    {z : ℂ} (hT : UniqueDiffWithinAt ℝ T z) (hmap : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hf : DifferentiableWithinAt ℝ f S (g z)) (v : ℂ) :
    fderivWithin ℝ (f ∘ g) T z v = fderivWithin ℝ f S (g z) (deriv g z * v) := by
  have hd := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h := (hf.hasFDerivWithinAt.comp z hd.hasFDerivWithinAt hmap).fderivWithin hT
  rw [h, ContinuousLinearMap.comp_apply]
  congr 1
  exact mul_comm _ _

private theorem mfderivWithin_comp_complex_mul {u : ℂ → M} {g : ℂ → ℂ}
    {T S : Set ℂ} {z : ℂ} (hT : UniqueDiffWithinAt ℝ T z) (hmap : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) Iₘ u S (g z))
    (q : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u ∘ g) T z q =
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S (g z) (deriv g z * q) := by
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z := (hg.restrictScalars ℝ).mdifferentiableAt
  have h := mfderivWithin_comp z hu hg'.mdifferentiableWithinAt hmap hT.uniqueMDiffWithinAt
  have hd := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hg'' : (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g T z q : ℂ) = deriv g z * q := by
    rw [mfderivWithin_eq_fderivWithin]
    change fderivWithin ℝ g T z q = _
    rw [hd.hasFDerivWithinAt.fderivWithin hT]
    exact mul_comm _ _
  exact (DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ, ℂ) z from q)).trans (by
    rw [ContinuousLinearMap.comp_apply, hg''])

private theorem areaDensity_comp_complex_mul [IsManifold Iₘ ∞ M] (form : SmoothTwoForm Iₘ M)
    {u : ℂ → M} {g : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hT : UniqueDiffWithinAt ℝ T z) (hmap : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) Iₘ u S (g z)) :
    boundaryAreaDensity form (u ∘ g) T z =
      ‖deriv g z‖ ^ 2 • boundaryAreaDensity form u S (g z) := by
  let D : ℂ →L[ℝ] TangentSpace Iₘ (u (g z)) := mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S (g z)
  let a := deriv g z
  simp only [boundaryAreaDensity, mfderivWithin_comp_complex_mul hT hmap hg hu, mul_one]
  change form.eval₂ (u (g z)) (D a) (D (a * Complex.I)) =
    ‖a‖ ^ 2 • form.eval₂ (u (g z)) (D 1) (D Complex.I)
  have hD (b : ℂ) : D b = b.re • D 1 + b.im • D I :=
    D.toLinearMap.apply_eq_re_smul_one_add_im_smul_I b
  have h : D (a * I) = (-a.im) • D 1 + a.re • D I := by
    rw [hD]
    simp
  rw [h, hD a]
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [SmoothBundleForm.eval₂_swap form _ (D Complex.I) (D 1), Complex.sq_norm,
    Complex.normSq_apply]
  ring

variable [FiniteDimensional ℝ E] [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [CompactSpace M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]

/-- The uniform small-area estimate for compact targets and a compact Lagrangian holds on
every relative ball of the closed unit disc. The same constants apply to both interior
and boundary centres and to every sufficiently late member of the convergent family. -/
theorem exists_eventually_uniform_relativeBall_area_estimate_disc
    {e : M → W} (he : Topology.IsEmbedding e) (he' : ContMDiff Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {J : OnePoint ℕ → SmoothAlmostComplexStructure Iₘ M}
    (hJ : ∀ p, form.Tames (J p))
    {hω : form.IsNondegenerate} {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ (x : M) z, z ∈ (extChartAt Iₘ x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄,
      ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 u 𝔻 → z ∈ 𝔻 → 0 < r →
      (∀ w ∈ 𝔻, mfderivWithin 𝓘(ℝ, ℂ) Iₘ u 𝔻 w I =
        J p (u w) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ u 𝔻 w (1 : ℂ))) →
      MapsTo u (sphere 0 1) (range i) →
      let S := ball z r ∩ 𝔻
      let a := boundaryAreaDensity form u 𝔻
      MapsTo u S (e ⁻¹' ball (e (u z)) η) →
      IntegrableOn a S → (∫ w in S, a w) < δ →
      r ^ 2 * ‖fderivWithin ℝ (e ∘ u) 𝔻 z‖ ^ 2 ≤ B * ∫ w in S, a w := by
  obtain ⟨η, hη, δ, hδ, B, hB, hmv⟩ :=
    exists_eventually_uniform_relativeBall_area_estimate_halfPlane he he' hJ hL hconv
  refine ⟨η, hη, δ, hδ, 16 * B, by positivity, ?_⟩
  filter_upwards [hmv] with p hp
  intro u z r hu hz hr hcr huL S a hum hai hsmall
  obtain ⟨α, x, hα, hx, hxn, heq⟩ := exists_rotatedCayley_center hz
  let g := rotatedCayley α
  let T := ball x (r / 2) ∩ boundaryHalfPlane
  let v := u ∘ g
  have hT : MeasurableSet T :=
    measurableSet_ball.inter (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hg (w : ℂ) (hw : w ∈ boundaryHalfPlane) : DifferentiableAt ℂ g w :=
    (hasDerivAt_rotatedCayley α hw).differentiableAt
  have hmap : MapsTo g boundaryHalfPlane 𝔻 := fun w hw ↦
    mem_closedBall_zero_iff.2 (by
      change ‖α * ((w - I) / (w + I))‖ ≤ 1
      rw [norm_mul, hα, one_mul]
      exact (norm_sub_I_div_add_I_le_one_iff (add_I_ne_zero_of_im_nonneg hw)).2 hw)
  have hTS : MapsTo g T S := by
    intro w hw
    refine ⟨mem_ball.2 ?_, hmap hw.2⟩
    calc
      dist (g w) z = dist (g w) (g x) := by rw [show g x = z from heq]
      _ ≤ 2 * dist w x := dist_rotatedCayley_le hα hw.2 hx
      _ < r := by linarith [mem_ball.1 hw.1]
  have hinj : InjOn g boundaryHalfPlane := by
    intro w hw w' hw' h
    apply bijOn_sub_I_div_add_I_im_nonneg.injOn hw hw'
    exact mul_left_cancel₀ (norm_ne_zero_iff.1 (hα.symm ▸ one_ne_zero)) h
  have hgc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 g boundaryHalfPlane :=
    contMDiffOn_iff_contDiffOn.2 fun w hw ↦ by
      have h : AnalyticAt ℂ g w := analyticAt_const.mul
        ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
          (add_I_ne_zero_of_im_nonneg hw))
      have hc : ContDiffAt ℝ ∞ g w := (h.restrictScalars (𝕜 := ℝ)).contDiffAt
      exact (hc.of_le (by simp)).contDiffWithinAt
  have hv := hu.comp hgc hmap
  have hunique : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hdu (w : ℂ) (hw : w ∈ boundaryHalfPlane) :=
    hu.mdifferentiableOn (by norm_num) _ (hmap hw)
  have hvcr (w : ℂ) (hw : w ∈ boundaryHalfPlane) :
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane w I =
        J p (v w) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane w (1 : ℂ)) := by
    let D : ℂ →L[ℝ] TangentSpace Iₘ (u (g w)) := mfderivWithin 𝓘(ℝ, ℂ) Iₘ u 𝔻 (g w)
    let A := (J p).toEndomorphism (u (g w))
    have heqCR : D I = A (D 1) := hcr _ (hmap hw)
    have hsq (ξ : TangentSpace Iₘ (u (g w))) : A (A ξ) = -ξ := (J p).apply_apply _ ξ
    have h := mfderivWithin_comp_complex_mul (hunique w hw) hmap (hg w hw) (hdu w hw)
    let Dv : ℂ →L[ℝ] TangentSpace Iₘ (u (g w)) :=
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ v boundaryHalfPlane w
    change Dv I = A (Dv 1)
    have h₁ : Dv 1 = D (deriv g w) := by
      have h' : Dv 1 = D (deriv g w * 1) := h 1
      rwa [mul_one] at h'
    exact (h I).trans
      ((D.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) heqCR hsq _).trans
        (congrArg A h₁.symm))
  have hvL (w : ℂ) (hw : w.im = 0) : v w ∈ range i := by
    have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
    apply huL
    rw [mem_sphere_zero_iff_norm]
    change ‖α * ((w - I) / (w + I))‖ = 1
    rw [norm_mul, hα, one_mul, hw', norm_div]
    exact norm_sub_I_div_norm_add_I_ofReal _
  have ha (w : ℂ) (hw : w ∈ T) :
      boundaryAreaDensity form v boundaryHalfPlane w = ‖deriv g w‖ ^ 2 • a (g w) :=
    areaDensity_comp_complex_mul form (hunique w hw.2) hmap (hg w hw.2) (hdu w hw.2)
  have hs : g '' T ⊆ S := hTS.image_subset
  have hgT (w : ℂ) (hw : w ∈ T) : DifferentiableAt ℂ g w := hg w hw.2
  have hInt : IntegrableOn (boundaryAreaDensity form v boundaryHalfPlane) T :=
    (integrableOn_congr_fun ha hT).2
      ((integrableOn_image_iff_integrableOn_norm_deriv_sq_smul hgT hT
        (hinj.mono inter_subset_right) a).1 (hai.mono_set hs))
  have harea := integral_image_eq_integral_norm_deriv_sq_smul hgT hT
    (hinj.mono inter_subset_right) a
  rw [← setIntegral_congr_fun hT ha] at harea
  have hnonneg (w : ℂ) (hw : w ∈ S) : 0 ≤ a w := by
    change 0 ≤ boundaryAreaDensity form u 𝔻 w
    rw [boundaryAreaDensity, hcr w hw.2]
    by_cases h : mfderivWithin 𝓘(ℝ, ℂ) Iₘ u 𝔻 w (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.mp (hJ p)) _ _ h).le
  have hbound : (∫ w in T, boundaryAreaDensity form v boundaryHalfPlane w) ≤ ∫ w in S, a w :=
    harea.symm.le.trans (setIntegral_mono_set hai
      (ae_restrict_of_forall_mem (measurableSet_ball.inter measurableSet_closedBall) hnonneg)
      (Eventually.of_forall hs))
  have hmaps : MapsTo v T (e ⁻¹' ball (e (v x)) η) := by
    intro w hw
    change e (u (g w)) ∈ ball (e (u (g x))) η
    rw [show g x = z from heq]
    exact hum (hTS hw)
  have hb := hp hx (half_pos hr) (hv.mono inter_subset_right)
    (fun w hw ↦ hvcr w hw.2) (fun w _ hw ↦ hvL w hw) hmaps hInt (hbound.trans_lt hsmall)
  have hgx : (1 / 2 : ℝ) ≤ ‖deriv g x‖ := by
    rw [(hasDerivAt_rotatedCayley α hx).deriv, norm_div, norm_mul, norm_mul, hα,
      norm_I, Complex.norm_two, mul_one, one_mul, norm_pow]
    apply (le_div_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (norm_add_I_ge_one hx)) 2)).2
    nlinarith [sq_le_sq₀ (norm_nonneg (x + I)) (by norm_num : (0 : ℝ) ≤ 2) |>.2 hxn]
  let L := fderivWithin ℝ (e ∘ u) 𝔻 z
  let L' := fderivWithin ℝ (e ∘ v) boundaryHalfPlane x
  have hfu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) 1 (e ∘ u) 𝔻 :=
    (he'.of_le (by simp)).comp_contMDiffOn (hu.of_le (by norm_num))
  have hf : DifferentiableWithinAt ℝ (e ∘ u) 𝔻 (g x) :=
    (contMDiffOn_iff_contDiffOn.mp hfu).differentiableOn_one _ (hmap hx)
  have hfchain (ξ : ℂ) : L' ξ = L (deriv g x * ξ) := by
    change fderivWithin ℝ ((e ∘ u) ∘ g) boundaryHalfPlane x ξ = _
    rw [fderivWithin_comp_complex_mul (hunique x hx) hmap (hg x hx) hf, show g x = z from heq]
  have hd : 0 < ‖deriv g x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hgx
  have hL' : ‖L‖ ≤ 2 * ‖L'‖ := by
    refine opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
    have hξ := hfchain ((deriv g x)⁻¹ * ξ)
    rw [← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.1 hd), one_mul] at hξ
    rw [← hξ]
    have hi : ‖deriv g x‖⁻¹ ≤ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_iff₀ hd).2 (by linarith)
    calc
      _ ≤ ‖L'‖ * ‖(deriv g x)⁻¹ * ξ‖ := L'.le_opNorm _
      _ = ‖L'‖ * (‖deriv g x‖⁻¹ * ‖ξ‖) := by rw [norm_mul, norm_inv]
      _ ≤ ‖L'‖ * (2 * ‖ξ‖) := by gcongr
      _ = 2 * ‖L'‖ * ‖ξ‖ := by ring
  calc
    r ^ 2 * ‖L‖ ^ 2 ≤ r ^ 2 * (2 * ‖L'‖) ^ 2 := by gcongr
    _ = 16 * ((r / 2) ^ 2 * ‖L'‖ ^ 2) := by ring
    _ ≤ 16 * (B * ∫ w in T, boundaryAreaDensity form v boundaryHalfPlane w) := by
      gcongr
    _ ≤ 16 * B * ∫ w in S, a w := by
      rw [mul_assoc]
      gcongr

end JainFirst
