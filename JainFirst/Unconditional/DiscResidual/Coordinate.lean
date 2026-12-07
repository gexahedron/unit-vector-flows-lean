module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import JainFirst.Native.NativeDiscFacePreglueMap
public import JainFirst.Native.NativeDiscFacePreglueDomainEstimates
import Mathlib.Tactic

/-!
# Derivatives of the actual disc coordinate of the face preglue

Action `face-pregluing--disc-residual`, Agent A, plane analysis.

The preglued disc coordinate is `discCoordinate upper node ε = cutoffCayley β ε ∘ sideCoordinate upper node`
with `β = insertionCutoff` (`NativeDiscFacePreglueCutoff.lean`). Writing `ζ = sideCoordinate upper node p`,
`h = ε β(ζ)` and `D = ζ + i h`, the map is `1 + (-2 i h) D⁻¹` wherever `D ≠ 0`, which exhibits the cancellation
of the leading terms of its derivative. This file records, at every point of the closed strip:

* `fderiv_discCoordinate_apply`: the derivative is `cayleyDeriv β (dβ ζ) ε ζ ∘ sideLinear upper`;
* the core `‖ζ‖ < 1/8`: the Cauchy–Riemann identity `∂_t = i ∂_s` and the exact value
  `‖∂_s‖ = 2ε / (re ζ² + (im ζ + ε)²)` (`fderiv_discCoordinate_core_cauchyRiemann`,
  `norm_fderiv_discCoordinate_core`);
* the transition `1/8 ≤ ‖ζ‖`: one constant `c`, chosen before the side, the node and the scale, with
  `‖fderiv‖ ≤ c ε` for `0 < ε ≤ 1` (`exists_fderiv_discCoordinate_transition_bound`);
* the far region `1/4 < ‖ζ‖`: the coordinate is locally the constant `1` (`discCoordinate_eventuallyEq_one`);
* the time offset `|p.2 - sideTime upper| = im ζ ≤ ‖ζ‖` and smoothness (`contDiffAt_discCoordinate`).
-/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.NativeDiscFacePreglue JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ## The side coordinate is affine -/

/-- Orientation sign of the side coordinate: `+1` on the lower side, `-1` on the upper side. -/
def sideSign (upper : Bool) : ℝ := if upper then -1 else 1

theorem norm_sideSign (upper : Bool) : ‖((sideSign upper : ℝ) : ℂ)‖ = 1 := by
  cases upper <;> simp [sideSign]

/-- The real-linear part `(a, b) ↦ σ (a + i b)` of the side coordinate. -/
def sideLinear (upper : Bool) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((sideSign upper : ℝ) : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (((sideSign upper : ℝ) : ℂ) * Complex.I)

theorem sideLinear_apply (upper : Bool) (w : ℝ × ℝ) :
    sideLinear upper w = ((sideSign upper : ℝ) : ℂ) * ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I) := by
  simp only [sideLinear, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.real_smul]
  ring

theorem sideLinear_one_zero (upper : Bool) :
    sideLinear upper (1, 0) = ((sideSign upper : ℝ) : ℂ) := by
  simp [sideLinear_apply]

theorem sideLinear_zero_one (upper : Bool) :
    sideLinear upper (0, 1) = Complex.I * sideLinear upper (1, 0) := by
  simp only [sideLinear_apply]
  push_cast
  ring

theorem norm_sideLinear_le (upper : Bool) : ‖sideLinear upper‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  rw [sideLinear_apply, norm_mul, norm_sideSign, one_mul]
  calc ‖(w.1 : ℂ) + (w.2 : ℂ) * Complex.I‖
        ≤ ‖(w.1 : ℂ)‖ + ‖(w.2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = ‖w.1‖ + ‖w.2‖ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    _ ≤ ‖w‖ + ‖w‖ := add_le_add (norm_fst_le w) (norm_snd_le w)
    _ = 2 * ‖w‖ := by ring

theorem sideCoordinate_eq_add (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    sideCoordinate upper node p = sideCoordinate upper node 0 + sideLinear upper p := by
  rw [sideLinear_apply]
  cases upper <;> apply Complex.ext <;>
    simp [sideCoordinate, sideSign] <;> ring

theorem hasFDerivAt_sideCoordinate (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (sideCoordinate upper node) (sideLinear upper) p := by
  have h : sideCoordinate upper node = fun q => sideCoordinate upper node 0 + sideLinear upper q :=
    funext (sideCoordinate_eq_add upper node)
  rw [h]
  exact (sideLinear upper).hasFDerivAt.const_add _

/-! ## The derivative of the cutoff Cayley insertion -/

/-- The real derivative of `cutoffCayley β ε` at `ζ` in the direction `v`, for a cutoff with derivative `β'`
at `ζ`: with `h = ε β ζ` and `D = ζ + i h`, it is `(-2 i h)·(-(D⁻¹ (v + i ε β' v) D⁻¹)) + D⁻¹ (-2 i ε β' v)`. -/
def cayleyDeriv (β : ℂ → ℝ) (β' : ℂ →L[ℝ] ℝ) (ε : ℝ) (ζ v : ℂ) : ℂ :=
  (-2 * Complex.I * ((ε * β ζ : ℝ) : ℂ)) *
      (-((ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ))⁻¹ * (v + Complex.I * ((ε * β' v : ℝ) : ℂ)) *
        (ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ))⁻¹)) +
    (ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ))⁻¹ * (-2 * Complex.I * ((ε * β' v : ℝ) : ℂ))

theorem hasFDerivAt_cutoffCayley {β : ℂ → ℝ} {β' : ℂ →L[ℝ] ℝ} {ε : ℝ} {ζ : ℂ}
    (hβ : HasFDerivAt β β' ζ) (hD : ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ) ≠ 0) :
    ∃ G : ℂ →L[ℝ] ℂ, HasFDerivAt (cutoffCayley β ε) G ζ ∧ ∀ v, G v = cayleyDeriv β β' ε ζ v := by
  have hh : HasFDerivAt (fun y : ℂ => ((ε * β y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (ε • β')) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ (hβ.const_mul ε)
  have hDd : HasFDerivAt (fun y : ℂ => y + Complex.I * ((ε * β y : ℝ) : ℂ))
      (ContinuousLinearMap.id ℝ ℂ + Complex.I • Complex.ofRealCLM.comp (ε • β')) ζ :=
    (hasFDerivAt_id ζ).add (hh.const_mul Complex.I)
  have hM : HasFDerivAt (fun y : ℂ => -2 * Complex.I * ((ε * β y : ℝ) : ℂ))
      ((-2 * Complex.I) • Complex.ofRealCLM.comp (ε • β')) ζ :=
    hh.const_mul _
  have hInv := (hasFDerivAt_inv' (𝕜 := ℝ) hD).comp ζ hDd
  have hQ := hM.fun_mul hInv
  have hG := hQ.const_add 1
  have heq : cutoffCayley β ε =ᶠ[𝓝 ζ] fun y =>
      1 + (-2 * Complex.I * ((ε * β y : ℝ) : ℂ)) *
        (Inv.inv ∘ fun y : ℂ => y + Complex.I * ((ε * β y : ℝ) : ℂ)) y := by
    filter_upwards [hDd.continuousAt.eventually_ne hD] with y hy
    simp only [Function.comp_apply, cutoffCayley]
    field_simp
    ring_nf
  refine ⟨_, hG.congr_of_eventuallyEq heq, fun v => ?_⟩
  simp only [cayleyDeriv, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.id_apply, Complex.ofRealCLM_apply,
    Function.comp_apply, smul_eq_mul]

theorem fderiv_cutoffCayley_apply {β : ℂ → ℝ} {β' : ℂ →L[ℝ] ℝ} {ε : ℝ} {ζ : ℂ}
    (hβ : HasFDerivAt β β' ζ) (hD : ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ) ≠ 0) (v : ℂ) :
    fderiv ℝ (cutoffCayley β ε) ζ v = cayleyDeriv β β' ε ζ v := by
  obtain ⟨G, hG, hGv⟩ := hasFDerivAt_cutoffCayley hβ hD
  rw [hG.fderiv, hGv]

theorem differentiableAt_cutoffCayley {β : ℂ → ℝ} {β' : ℂ →L[ℝ] ℝ} {ε : ℝ} {ζ : ℂ}
    (hβ : HasFDerivAt β β' ζ) (hD : ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ) ≠ 0) :
    DifferentiableAt ℝ (cutoffCayley β ε) ζ := by
  obtain ⟨G, hG, -⟩ := hasFDerivAt_cutoffCayley hβ hD
  exact hG.differentiableAt

/-- The elementary estimate behind the transition bound, for the formula of `cayleyDeriv`. -/
theorem norm_cayleyFormula_le (D v : ℂ) (h b : ℝ) :
    ‖(-2 * Complex.I * (h : ℂ)) * (-(D⁻¹ * (v + Complex.I * (b : ℂ)) * D⁻¹)) +
        D⁻¹ * (-2 * Complex.I * (b : ℂ))‖ ≤
      2 * |h| * (‖D‖⁻¹ ^ 2 * (‖v‖ + |b|)) + ‖D‖⁻¹ * (2 * |b|) := by
  have hv : ‖v + Complex.I * (b : ℂ)‖ ≤ ‖v‖ + |b| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e1 : ‖(-2 * Complex.I * (h : ℂ)) * (-(D⁻¹ * (v + Complex.I * (b : ℂ)) * D⁻¹))‖ =
      2 * |h| * (‖D‖⁻¹ ^ 2 * ‖v + Complex.I * (b : ℂ)‖) := by
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, h2]
    ring
  have e2 : ‖D⁻¹ * (-2 * Complex.I * (b : ℂ))‖ = ‖D‖⁻¹ * (2 * |b|) := by
    simp only [norm_mul, norm_neg, norm_inv, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, h2]
    ring
  refine (norm_add_le _ _).trans ?_
  rw [e1, e2]
  have hmid : ‖D‖⁻¹ ^ 2 * ‖v + Complex.I * (b : ℂ)‖ ≤ ‖D‖⁻¹ ^ 2 * (‖v‖ + |b|) :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℝ) ≤ 2 * |h|)
  linarith

theorem norm_cayleyDeriv_le {β : ℂ → ℝ} {β' : ℂ →L[ℝ] ℝ} {ε : ℝ} {ζ : ℂ} (v : ℂ) :
    ‖cayleyDeriv β β' ε ζ v‖ ≤
      2 * |ε * β ζ| * (‖ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ)‖⁻¹ ^ 2 * (‖v‖ + |ε * β' v|)) +
        ‖ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ)‖⁻¹ * (2 * |ε * β' v|) :=
  norm_cayleyFormula_le _ _ _ _

/-! ## The disc coordinate -/

theorem discCoordinate_eq_comp (upper : Bool) (node ε : ℝ) :
    discCoordinate upper node ε = cutoffCayley insertionCutoff ε ∘ sideCoordinate upper node :=
  rfl

theorem hasFDerivAt_insertionCutoff (z : ℂ) :
    HasFDerivAt insertionCutoff (fderiv ℝ insertionCutoff z) z :=
  (insertionCutoff_contDiff.differentiable (by simp) z).hasFDerivAt

theorem sideCoordinate_denominator_ne_zero (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    sideCoordinate upper node p +
        Complex.I * ((ε * insertionCutoff (sideCoordinate upper node p) : ℝ) : ℂ) ≠ 0 :=
  cutoffCayley_denominator_ne_zero insertionCutoff insertionCutoff_nonneg insertionCutoff_pos_zero hε
    (sideCoordinate_mem_halfPlane upper node hp)

theorem hasFDerivAt_discCoordinate (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    HasFDerivAt (discCoordinate upper node ε)
      ((fderiv ℝ (cutoffCayley insertionCutoff ε) (sideCoordinate upper node p)).comp
        (sideLinear upper)) p := by
  rw [discCoordinate_eq_comp]
  exact (differentiableAt_cutoffCayley (hasFDerivAt_insertionCutoff _)
    (sideCoordinate_denominator_ne_zero upper node hε hp)).hasFDerivAt.comp p
      (hasFDerivAt_sideCoordinate upper node p)

theorem differentiableAt_discCoordinate (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    DifferentiableAt ℝ (discCoordinate upper node ε) p :=
  (hasFDerivAt_discCoordinate upper node hε hp).differentiableAt

/-- The explicit derivative at every point of the closed strip. -/
theorem fderiv_discCoordinate_apply (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (w : ℝ × ℝ) :
    fderiv ℝ (discCoordinate upper node ε) p w =
      cayleyDeriv insertionCutoff (fderiv ℝ insertionCutoff (sideCoordinate upper node p)) ε
        (sideCoordinate upper node p) (sideLinear upper w) := by
  rw [(hasFDerivAt_discCoordinate upper node hε hp).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_cutoffCayley_apply (hasFDerivAt_insertionCutoff _)
      (sideCoordinate_denominator_ne_zero upper node hε hp)]

theorem contDiffAt_cutoffCayley {β : ℂ → ℝ} {ε : ℝ} {ζ : ℂ} (hβ : ContDiffAt ℝ ∞ β ζ)
    (hD : ζ + Complex.I * ((ε * β ζ : ℝ) : ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ (cutoffCayley β ε) ζ := by
  have ht : ContDiffAt ℝ ∞ (fun z : ℂ ↦ ((ε * β z : ℝ) : ℂ)) ζ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (contDiffAt_const.mul hβ)
  have hI : ContDiffAt ℝ ∞ (fun z : ℂ ↦ Complex.I * ((ε * β z : ℝ) : ℂ)) ζ :=
    contDiffAt_const.mul ht
  unfold cutoffCayley
  simp only [div_eq_mul_inv]
  exact (contDiffAt_id.sub hI).mul ((contDiffAt_id.add hI).inv hD)

/-- Smoothness of the disc coordinate at every point of the closed strip (in the ambient plane). -/
theorem contDiffAt_discCoordinate (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    ContDiffAt ℝ ∞ (discCoordinate upper node ε) p := by
  rw [discCoordinate_eq_comp]
  exact (contDiffAt_cutoffCayley insertionCutoff_contDiff.contDiffAt
    (sideCoordinate_denominator_ne_zero upper node hε hp)).comp p
      (sideCoordinate_contDiff upper node).contDiffAt

/-! ## The core -/

theorem insertionCutoff_eventuallyEq_one {z : ℂ} (hz : ‖z‖ < 1 / 8) :
    insertionCutoff =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with y hy
  exact insertionCutoff_one hy.le

theorem fderiv_insertionCutoff_core {z : ℂ} (hz : ‖z‖ < 1 / 8) :
    fderiv ℝ insertionCutoff z = 0 := by
  rw [(insertionCutoff_eventuallyEq_one hz).fderiv_eq]
  exact fderiv_const_apply _

/-- On the core the derivative is the complex-linear map `v ↦ 2iε σ v / (ζ + iε)²`. -/
theorem fderiv_discCoordinate_core_apply (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (hcore : ‖sideCoordinate upper node p‖ < 1 / 8)
    (w : ℝ × ℝ) :
    fderiv ℝ (discCoordinate upper node ε) p w =
      2 * Complex.I * (ε : ℂ) * sideLinear upper w /
        (sideCoordinate upper node p + Complex.I * (ε : ℂ)) ^ 2 := by
  have hD := sideCoordinate_denominator_ne_zero upper node hε hp
  rw [insertionCutoff_one hcore.le, mul_one] at hD
  rw [fderiv_discCoordinate_apply upper node hε hp, fderiv_insertionCutoff_core hcore]
  unfold cayleyDeriv
  rw [insertionCutoff_one hcore.le]
  simp only [zero_apply, mul_zero, mul_one, Complex.ofReal_zero, add_zero]
  field_simp

/-- Cauchy–Riemann on the core: `∂_t w = i ∂_s w`. -/
theorem fderiv_discCoordinate_core_cauchyRiemann (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (hcore : ‖sideCoordinate upper node p‖ < 1 / 8) :
    fderiv ℝ (discCoordinate upper node ε) p (0, 1) =
      Complex.I * fderiv ℝ (discCoordinate upper node ε) p (1, 0) := by
  rw [fderiv_discCoordinate_core_apply upper node hε hp hcore,
    fderiv_discCoordinate_core_apply upper node hε hp hcore, sideLinear_zero_one]
  ring

/-- The exact size of `∂_s w` on the core. -/
theorem norm_fderiv_discCoordinate_core (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (hcore : ‖sideCoordinate upper node p‖ < 1 / 8) :
    ‖fderiv ℝ (discCoordinate upper node ε) p (1, 0)‖ =
      2 * ε / ((sideCoordinate upper node p).re ^ 2 + ((sideCoordinate upper node p).im + ε) ^ 2) := by
  rw [fderiv_discCoordinate_core_apply upper node hε hp hcore, sideLinear_one_zero, norm_div,
    norm_mul, norm_mul, norm_mul, norm_sideSign, norm_pow, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

theorem norm_fderiv_discCoordinate_core_le (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) (hcore : ‖sideCoordinate upper node p‖ < 1 / 8) :
    ‖fderiv ℝ (discCoordinate upper node ε) p (1, 0)‖ ≤
      2 * ε / ((sideCoordinate upper node p).re ^ 2 + ((sideCoordinate upper node p).im + ε) ^ 2) :=
  (norm_fderiv_discCoordinate_core upper node hε hp hcore).le

/-! ## The transition region -/

/-- The derivative of the fixed insertion cutoff is bounded (compact support and continuity). -/
theorem exists_norm_fderiv_insertionCutoff_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, ‖fderiv ℝ insertionCutoff z‖ ≤ L := by
  have hc : Continuous (fderiv ℝ insertionCutoff) :=
    insertionCutoff_contDiff.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ insertionCutoff) := by
    have : HasCompactSupport insertionCutoff := insertionBump.hasCompactSupport
    exact this.fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

/-- One constant, chosen before the side, the node and the scale, bounds the whole derivative of the
disc coordinate by `c ε` away from the core. -/
theorem exists_fderiv_discCoordinate_transition_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (upper : Bool) (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ p ∈ Floer.closedStrip, 1 / 8 ≤ ‖sideCoordinate upper node p‖ →
        ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ c * ε ∧
        ‖fderiv ℝ (discCoordinate upper node ε) p (1, 0)‖ ≤ c * ε ∧
        ‖fderiv ℝ (discCoordinate upper node ε) p (0, 1)‖ ≤ c * ε := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_fderiv_insertionCutoff_le
  refine ⟨2 * (128 * (1 + L) + 16 * L), by positivity, ?_⟩
  intro upper node ε hε hε1 p hp hfar
  set ζ := sideCoordinate upper node p with hζ
  have hζmem : ζ ∈ upperHalfPlane := sideCoordinate_mem_halfPlane upper node hp
  set D := ζ + Complex.I * ((ε * insertionCutoff ζ : ℝ) : ℂ) with hDdef
  have hDge : ‖ζ‖ ≤ ‖D‖ :=
    cutoffCayley_denominator_norm_ge insertionCutoff insertionCutoff_nonneg hε.le hζmem
  have hDpos : 0 < ‖D‖ := by linarith
  have hDinv : ‖D‖⁻¹ ≤ 8 := by
    rw [inv_le_comm₀ hDpos (by norm_num)]
    linarith
  have hDinv0 : 0 ≤ ‖D‖⁻¹ := inv_nonneg.mpr hDpos.le
  have hβ0 := insertionCutoff_nonneg ζ
  have hβ1 := insertionCutoff_le_one ζ
  have hh : |ε * insertionCutoff ζ| ≤ ε := by
    rw [abs_of_nonneg (mul_nonneg hε.le hβ0)]
    nlinarith
  -- the derivative of the cutoff Cayley map
  have hGle : ‖fderiv ℝ (cutoffCayley insertionCutoff ε) ζ‖ ≤ (128 * (1 + L) + 16 * L) * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_cutoffCayley_apply (hasFDerivAt_insertionCutoff ζ)
      (sideCoordinate_denominator_ne_zero upper node hε hp)]
    refine (norm_cayleyDeriv_le v).trans ?_
    have hβv : |ε * fderiv ℝ insertionCutoff ζ v| ≤ ε * (L * ‖v‖) := by
      rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      exact ((fderiv ℝ insertionCutoff ζ).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hL ζ) (norm_nonneg v))
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    have hsq : ‖D‖⁻¹ ^ 2 ≤ 64 := by nlinarith
    have hA : ‖v‖ + |ε * fderiv ℝ insertionCutoff ζ v| ≤ (1 + L) * ‖v‖ := by
      have : ε * (L * ‖v‖) ≤ L * ‖v‖ := by
        have := mul_le_mul_of_nonneg_right hε1 (mul_nonneg hL0 hv0)
        linarith
      linarith
    have hA0 : 0 ≤ ‖v‖ + |ε * fderiv ℝ insertionCutoff ζ v| := by positivity
    calc 2 * |ε * insertionCutoff ζ| *
            (‖D‖⁻¹ ^ 2 * (‖v‖ + |ε * fderiv ℝ insertionCutoff ζ v|)) +
          ‖D‖⁻¹ * (2 * |ε * fderiv ℝ insertionCutoff ζ v|)
        ≤ 2 * ε * (64 * ((1 + L) * ‖v‖)) + 8 * (2 * (ε * (L * ‖v‖))) := by
          gcongr
      _ = (128 * (1 + L) + 16 * L) * ε * ‖v‖ := by ring
  have hfd : fderiv ℝ (discCoordinate upper node ε) p =
      (fderiv ℝ (cutoffCayley insertionCutoff ε) ζ).comp (sideLinear upper) :=
    (hasFDerivAt_discCoordinate upper node hε hp).fderiv
  have hmain : ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤
      2 * (128 * (1 + L) + 16 * L) * ε := by
    rw [hfd]
    calc ‖(fderiv ℝ (cutoffCayley insertionCutoff ε) ζ).comp (sideLinear upper)‖
        ≤ ‖fderiv ℝ (cutoffCayley insertionCutoff ε) ζ‖ * ‖sideLinear upper‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ((128 * (1 + L) + 16 * L) * ε) * 2 :=
          mul_le_mul hGle (norm_sideLinear_le upper) (norm_nonneg _) (by positivity)
      _ = 2 * (128 * (1 + L) + 16 * L) * ε := by ring
  have hunit : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 →
      ‖fderiv ℝ (discCoordinate upper node ε) p w‖ ≤ 2 * (128 * (1 + L) + 16 * L) * ε := by
    intro w hw
    calc ‖fderiv ℝ (discCoordinate upper node ε) p w‖
        ≤ ‖fderiv ℝ (discCoordinate upper node ε) p‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * (128 * (1 + L) + 16 * L) * ε) * 1 :=
          mul_le_mul hmain hw (norm_nonneg _) (by positivity)
      _ = 2 * (128 * (1 + L) + 16 * L) * ε := mul_one _
  exact ⟨hmain, hunit (1, 0) (by simp), hunit (0, 1) (by simp)⟩

/-! ## The far region -/

/-- Outside the radius `1/4` the disc coordinate is locally the marked value `1`. -/
theorem discCoordinate_eventuallyEq_one (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 < ‖sideCoordinate upper node p‖) :
    discCoordinate upper node ε =ᶠ[𝓝 p] fun _ => 1 := by
  have hc : Continuous fun q => ‖sideCoordinate upper node q‖ :=
    (sideCoordinate_contDiff upper node).continuous.norm
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hfar] with q hq
  exact cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
    (insertionCutoff_eq_zero hq.le)

theorem fderiv_discCoordinate_far (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 < ‖sideCoordinate upper node p‖) :
    fderiv ℝ (discCoordinate upper node ε) p = 0 := by
  rw [(discCoordinate_eventuallyEq_one upper node ε hfar).fderiv_eq]
  exact fderiv_const_apply _

theorem one_quarter_lt_norm_sideCoordinate (upper : Bool) (node : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 < |p.1 - node|) : 1 / 4 < ‖sideCoordinate upper node p‖ :=
  hfar.trans_le (abs_longitudinal_le_norm_sideCoordinate upper node p)

theorem discCoordinate_eventuallyEq_one_of_far (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 < |p.1 - node|) :
    discCoordinate upper node ε =ᶠ[𝓝 p] fun _ => 1 :=
  discCoordinate_eventuallyEq_one upper node ε (one_quarter_lt_norm_sideCoordinate upper node hfar)

/-- On the sphere `‖ζ‖ = 1/4` and beyond the cutoff vanishes, and so does its derivative (a minimum of the
nonnegative cutoff). -/
theorem fderiv_insertionCutoff_of_one_quarter_le {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) :
    fderiv ℝ insertionCutoff z = 0 := by
  have hmin : IsLocalMin insertionCutoff z :=
    Filter.Eventually.of_forall fun y => by
      rw [insertionCutoff_eq_zero hz]
      exact insertionCutoff_nonneg y
  exact hmin.fderiv_eq_zero

theorem discCoordinate_eq_one_of_one_quarter_le (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 ≤ ‖sideCoordinate upper node p‖) : discCoordinate upper node ε p = 1 :=
  cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
    (insertionCutoff_eq_zero hfar)

/-- The derivative vanishes on the closed far region `1/4 ≤ ‖ζ‖`, at every point of the plane. -/
theorem fderiv_discCoordinate_of_one_quarter_le (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 ≤ ‖sideCoordinate upper node p‖) :
    fderiv ℝ (discCoordinate upper node ε) p = 0 := by
  set ζ := sideCoordinate upper node p with hζ
  have hβ : insertionCutoff ζ = 0 := insertionCutoff_eq_zero hfar
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfar
    norm_num at hfar
  have hD : ζ + Complex.I * ((ε * insertionCutoff ζ : ℝ) : ℂ) ≠ 0 := by
    rw [hβ, mul_zero, Complex.ofReal_zero, mul_zero, add_zero]
    exact hζ0
  have hcomp : HasFDerivAt (discCoordinate upper node ε)
      ((fderiv ℝ (cutoffCayley insertionCutoff ε) ζ).comp (sideLinear upper)) p := by
    rw [discCoordinate_eq_comp]
    exact (differentiableAt_cutoffCayley (hasFDerivAt_insertionCutoff _) hD).hasFDerivAt.comp p
      (hasFDerivAt_sideCoordinate upper node p)
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply,
    fderiv_cutoffCayley_apply (hasFDerivAt_insertionCutoff _) hD,
    fderiv_insertionCutoff_of_one_quarter_le hfar]
  unfold cayleyDeriv
  rw [hβ]
  simp

theorem fderiv_discCoordinate_far_longitudinal (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hfar : 1 / 4 ≤ |p.1 - node|) :
    fderiv ℝ (discCoordinate upper node ε) p = 0 :=
  fderiv_discCoordinate_of_one_quarter_le upper node ε
    (hfar.trans (abs_longitudinal_le_norm_sideCoordinate upper node p))

/-- Inside the radius `1/4`, at interior points of the strip, the disc coordinate lies in the open disc. -/
theorem norm_discCoordinate_lt_one (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.openStrip) (hnear : ‖sideCoordinate upper node p‖ < 1 / 4) :
    ‖discCoordinate upper node ε p‖ < 1 := by
  set ζ := sideCoordinate upper node p with hζ
  have hβpos : 0 < insertionCutoff ζ := by
    apply insertionBump.pos_of_mem_ball
    simpa only [Metric.mem_ball, dist_zero_right, insertionBump] using hnear
  have hpos : 0 < ε * insertionCutoff ζ := mul_pos hε hβpos
  have him : 0 < ζ.im := by
    rw [hζ, sideCoordinate_im]
    cases upper
    · exact hp.1
    · simpa only [↓reduceIte, sub_pos] using hp.2
  have hD : ζ + Complex.I * ((ε * insertionCutoff ζ : ℝ) : ℂ) ≠ 0 :=
    cutoffCayley_denominator_ne_zero insertionCutoff insertionCutoff_nonneg insertionCutoff_pos_zero
      hε (le_of_lt him)
  have hlt : ‖ζ - Complex.I * ((ε * insertionCutoff ζ : ℝ) : ℂ)‖ <
      ‖ζ + Complex.I * ((ε * insertionCutoff ζ : ℝ) : ℂ)‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add,
      add_zero]
    nlinarith [mul_pos him hpos]
  show ‖cutoffCayley insertionCutoff ε ζ‖ < 1
  rw [cutoffCayley, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hD)).2 hlt

/-! ## The time offset -/

theorem openStrip_subset_closedStrip : Floer.openStrip ⊆ Floer.closedStrip :=
  fun _ hz => Ioo_subset_Icc_self hz

/-- The distance to the attaching side is the imaginary part of the side coordinate. -/
theorem abs_sub_sideTime_eq_im (upper : Bool) (node : ℝ) {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) :
    |p.2 - sideTime upper| = (sideCoordinate upper node p).im := by
  rw [sideCoordinate_im]
  cases upper
  · simp only [sideTime, Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact abs_of_nonneg hp.1
  · simp only [sideTime, ↓reduceIte]
    rw [abs_sub_comm]
    exact abs_of_nonneg (sub_nonneg.mpr hp.2)

theorem sideCoordinate_im_nonneg (upper : Bool) (node : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Floer.closedStrip) : 0 ≤ (sideCoordinate upper node p).im :=
  sideCoordinate_mem_halfPlane upper node hp

theorem sideCoordinate_im_pos (upper : Bool) (node : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Floer.openStrip) : 0 < (sideCoordinate upper node p).im := by
  rw [sideCoordinate_im]
  cases upper
  · exact hp.1
  · simpa only [↓reduceIte, sub_pos] using hp.2

theorem sideCoordinate_im_le_norm (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    (sideCoordinate upper node p).im ≤ ‖sideCoordinate upper node p‖ :=
  (le_abs_self _).trans (Complex.abs_im_le_norm _)

theorem abs_sub_sideTime_le_norm (upper : Bool) (node : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Floer.closedStrip) :
    |p.2 - sideTime upper| ≤ ‖sideCoordinate upper node p‖ := by
  rw [abs_sub_sideTime_eq_im upper node hp]
  exact sideCoordinate_im_le_norm upper node p

end JainFirst.Unconditional.DiscResidual
