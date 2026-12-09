module

public import JainFirst.StableExtraction2Rescaling
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Cayley source maps for the finite-distance rescaling branch

A dilation followed by a rotated Cayley map sends the entire closed half-plane
into the original closed disc. Its displacement and derivative are bounded by
the rescaling factor uniformly on compact windows. Finite normalized boundary
distance puts those windows inside the relative balls supplied by Hofer's lemma.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

/-- Precomposition of a real linear map on the complex plane by complex
multiplication scales its operator norm by the absolute value of the scalar. -/
theorem norm_comp_complex_scalar
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℂ →L[ℝ] W) (a : ℂ) :
    ‖L.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)‖ =
      ‖L‖ * ‖a‖ := by
  let A (a : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ
  have hA (a : ℂ) : ‖A a‖ = ‖a‖ := by
    change ‖(ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ‖ = ‖a‖
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  apply le_antisymm
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [hA])
  · by_cases ha : a = 0
    · simp [ha]
    have heq : (L.comp (A a)).comp (A a⁻¹) = L := by
      ext z
      simp [A, ContinuousLinearMap.comp_apply, ha]
    calc
      ‖L‖ * ‖a‖ = ‖(L.comp (A a)).comp (A a⁻¹)‖ * ‖a‖ := by rw [heq]
      _ ≤ (‖L.comp (A a)‖ * ‖A a⁻¹‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖L.comp (A a)‖ := by rw [hA, norm_inv]; field_simp [norm_ne_zero_iff.2 ha]

/-- A holomorphic source change scales the full real within-derivative norm by
the modulus of its complex derivative, including at a source boundary point. -/
theorem norm_fderivWithin_comp_complex
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℂ → W} {g : ℂ → ℂ} {S T : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hm : MapsTo g S T)
    (hg : DifferentiableAt ℂ g z) (hu : DifferentiableWithinAt ℝ u T (g z)) :
    ‖fderivWithin ℝ (u ∘ g) S z‖ = ‖fderivWithin ℝ u T (g z)‖ * ‖deriv g z‖ := by
  have h := hu.hasFDerivWithinAt.comp z
    (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt hm
  rw [h.fderivWithin hS]
  exact norm_comp_complex_scalar _ _

/-- The rotated Cayley map at a positive real rescaling factor. -/
@[expose] def halfPlaneRescale (ζ : ℂ) (ε : ℝ) (z : ℂ) : ℂ :=
  ζ * (I - (ε : ℂ) * z) / ((ε : ℂ) * z + I)

private theorem one_le_norm_add_I {z : ℂ} (hz : 0 ≤ z.im) : 1 ≤ ‖z + I‖ := by
  calc
    1 ≤ (z + I).im := by simp only [add_im, I_im]; linarith
    _ ≤ |(z + I).im| := le_abs_self _
    _ ≤ ‖z + I‖ := abs_im_le_norm _

private theorem im_scale_nonneg {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ}
    (hz : z ∈ boundaryHalfPlane) : 0 ≤ ((ε : ℂ) * z).im := by
  simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
    mul_nonneg hε (show 0 ≤ z.im from hz)

/-- Positive real dilation and a rotated Cayley map are smooth on the closed half-plane. -/
theorem contDiffOn_halfPlaneRescale {ζ : ℂ} {ε : ℝ} (hε : 0 ≤ ε) :
    ContDiffOn ℝ ∞ (halfPlaneRescale ζ ε) boundaryHalfPlane := by
  intro z hz
  have hn : (ε : ℂ) * z + I ≠ 0 := add_I_ne_zero_of_im_nonneg (im_scale_nonneg hε hz)
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦ ζ * (I - (ε : ℂ) * w)) z := by fun_prop
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ (ε : ℂ) * w + I) z := by fun_prop
  exact ((hnum.div hden hn).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

/-- A unit rotation of the rescaled Cayley map takes the closed half-plane into the disc. -/
theorem mapsTo_halfPlaneRescale {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) :
    MapsTo (halfPlaneRescale ζ ε) boundaryHalfPlane Floer.closedDisc :=
  fun _z hz ↦ mem_closedBall_zero_iff.2
    (norm_mul_I_sub_div_add_I_le_one hζ.le (im_scale_nonneg hε hz))

/-- The real trace of the rescaled Cayley map lies on the unit circle. -/
theorem halfPlaneRescale_mem_discBoundary {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ε : ℝ} {z : ℂ} (hz : z.im = 0) :
    halfPlaneRescale ζ ε z ∈ Floer.discBoundary := by
  have he : (ε : ℂ) * z = (ε * z.re : ℝ) := by
    apply Complex.ext <;> simp [hz]
  apply mem_sphere_zero_iff_norm.2
  simp only [halfPlaneRescale, norm_div, norm_mul, hζ, one_mul, he]
  rw [norm_sub_rev, norm_sub_I_div_norm_add_I_ofReal]

/-- The displacement from the boundary centre is at most twice the scale times
source norm. The estimate holds on the complete closed half-plane. -/
theorem norm_halfPlaneRescale_sub_le {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ boundaryHalfPlane) :
    ‖halfPlaneRescale ζ ε z - ζ‖ ≤ 2 * ε * ‖z‖ := by
  have hi := im_scale_nonneg hε hz
  have hn := add_I_ne_zero_of_im_nonneg hi
  have heq : halfPlaneRescale ζ ε z - ζ =
      -2 * ζ * ((ε : ℂ) * z) / ((ε : ℂ) * z + I) := by
    dsimp [halfPlaneRescale]
    field_simp [hn]
    ring
  rw [heq, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, hζ,
    mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  simpa only [mul_assoc] using div_le_self
    (show 0 ≤ 2 * ε * ‖z‖ from mul_nonneg (mul_nonneg (by norm_num) hε) (norm_nonneg _))
    (one_le_norm_add_I hi)

/-- The complex derivative of the rescaled Cayley map. -/
theorem hasDerivAt_halfPlaneRescale {ζ : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℂ} (hz : z ∈ boundaryHalfPlane) :
    HasDerivAt (halfPlaneRescale ζ ε)
      (-2 * I * ζ * ε / ((ε : ℂ) * z + I) ^ 2) z := by
  have hn := add_I_ne_zero_of_im_nonneg (im_scale_nonneg hε hz)
  have hd := (hasDerivAt_id z).const_mul (ε : ℂ)
  have h := (((hasDerivAt_const z I).sub hd).const_mul ζ).div
    (hd.add_const I) hn
  simp only [Pi.sub_apply, id_eq] at h
  rw [show halfPlaneRescale ζ ε =
    ((fun y : ℂ ↦ ζ * (I - (ε : ℂ) * y)) / fun y : ℂ ↦ (ε : ℂ) * y + I) from
      funext fun _ ↦ rfl]
  convert h using 1
  ring

/-- The derivative of the rotated rescaled Cayley map is bounded by twice its scale. -/
theorem norm_deriv_halfPlaneRescale_le {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) {z : ℂ} (hz : z ∈ boundaryHalfPlane) :
    ‖deriv (halfPlaneRescale ζ ε) z‖ ≤ 2 * ε := by
  rw [(hasDerivAt_halfPlaneRescale hε hz).deriv, norm_div, norm_mul, norm_mul,
    norm_mul, norm_neg, norm_ofNat, norm_I, hζ, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hε, norm_pow]
  simp only [mul_one]
  apply div_le_self (by positivity)
  have hn := one_le_norm_add_I (im_scale_nonneg hε hz)
  nlinarith

/-- Finite normalized boundary distance ensures that every fixed half-plane window
eventually maps into the shrinking relative Hofer ball about the normalized centre. -/
theorem eventually_halfPlaneRescale_mem_hoferBall
    {c ζ : ℕ → ℂ} {ε R : ℕ → ℝ} {b : ℝ}
    (hc : ∀ n, c n ∈ Floer.closedDisc) (hζ : ∀ n, ‖ζ n‖ = 1)
    (hdir : ∀ n, c n = ‖c n‖ • ζ n) (hε : ∀ n, 0 < ε n)
    (hgap : Tendsto (fun n ↦ (1 - ‖c n‖) / ε n) atTop (𝓝 b))
    (hR : Tendsto R atTop atTop) (r : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 r,
      dist (c n) (halfPlaneRescale (ζ n) (ε n) z) ≤ ε n * R n := by
  filter_upwards [hgap.eventually (gt_mem_nhds (lt_add_one b)),
    hR.eventually_ge_atTop (2 * r + b + 1)] with n hn hRn z hz
  have hdist : ‖ζ n - c n‖ = 1 - ‖c n‖ := by
    have hd : ζ n - c n = (1 - ‖c n‖) • ζ n := by
      calc
        ζ n - c n = ζ n - ‖c n‖ • ζ n := congrArg (fun w ↦ ζ n - w) (hdir n)
        _ = (1 - ‖c n‖) • ζ n := by module
    rw [hd, norm_smul, Real.norm_of_nonneg
      (sub_nonneg.2 (mem_closedBall_zero_iff.1 (hc n))), hζ n, mul_one]
  have hsmall : 1 - ‖c n‖ ≤ ε n * (b + 1) := by
    exact (div_le_iff₀ (hε n)).1 hn.le |>.trans_eq (mul_comm _ _)
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖halfPlaneRescale (ζ n) (ε n) z - c n‖ ≤
        ‖halfPlaneRescale (ζ n) (ε n) z - ζ n‖ + ‖ζ n - c n‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ε n * ‖z‖ + (1 - ‖c n‖) :=
      add_le_add (norm_halfPlaneRescale_sub_le (hζ n) (hε n).le hz.1) hdist.le
    _ ≤ 2 * ε n * r + ε n * (b + 1) := add_le_add
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz.2)
        (mul_nonneg (by norm_num) (hε n).le)) hsmall
    _ ≤ ε n * R n := by nlinarith [hε n]

end JainFirst.StableExtraction
