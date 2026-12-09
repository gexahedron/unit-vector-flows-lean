module

public import JainFirst.Analysis.FredholmValueEstimate
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# CLOSE at every zero: quasilinear sections read by their values

The native strip and polygon sections have the **quasilinear feature form**

`s x = 𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x)`,

where `Λ` reads the continuous values of the state (and the finite-dimensional domain
parameter), `𝔅 f` is the coefficient operator acting on the weighted jet and `𝔠 f` is a
zeroth-order/inhomogeneous term; both depend on the state only through the bounded features
`f₀ + Λ x` (sup norm). This module proves, for such sections and at an **arbitrary** zero `x₀`
whose derivative has closed range and finite-dimensional kernel on which `Λ` is injective (the
Fredholm property of the chart at that zero):

* `hasFDerivAt_quasilinearFeature`: the section has derivative
  `L = 𝔅 f₁ + (D𝔅 ∘ Λ)(·) x₀ + D𝔠 ∘ Λ` at `x₀` (`f₁ = f₀ + Λ x₀`);
* `exists_norm_sub_le_of_quasilinearFeature_zero`: **every** zero `x` (no a priori ball in the
  Banach norm) whose readout satisfies `‖Λ (x - x₀)‖ < ρ` obeys
  `‖x - x₀‖ ≤ K ‖Λ (x - x₀)‖`;
* `tendsto_of_quasilinearFeature_zero`: zeros whose readouts converge to that of `x₀` converge
  to `x₀` in the Banach norm.

For the native charts this is the analytic content of local coverage (O-loc): solutions that are
`C⁰`-close (values and domain parameter) to a chart zero are close to it in `W^{1,4}_δ`. It
needs neither elliptic estimates nor uniform exponential decay beyond membership of the
recovered state in the completion.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Close

variable {X Y Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The derivative of a quasilinear feature section at a point. -/
def quasilinearFeatureDerivative (𝔅 : Φ → X →L[ℝ] Y) (Λ : X →L[ℝ] Φ) (f₀ : Φ) (x₀ : X)
    (D𝔅 : Φ →L[ℝ] X →L[ℝ] Y) (D𝔠 : Φ →L[ℝ] Y) : X →L[ℝ] Y :=
  𝔅 (f₀ + Λ x₀) + (D𝔅.flip x₀).comp Λ + D𝔠.comp Λ

/-- The quasilinear feature section has the expected derivative. -/
theorem hasFDerivAt_quasilinearFeature (𝔅 : Φ → X →L[ℝ] Y) (𝔠 : Φ → Y) (Λ : X →L[ℝ] Φ)
    (f₀ : Φ) (x₀ : X) {D𝔅 : Φ →L[ℝ] X →L[ℝ] Y} {D𝔠 : Φ →L[ℝ] Y}
    (h𝔅 : HasFDerivAt 𝔅 D𝔅 (f₀ + Λ x₀)) (h𝔠 : HasFDerivAt 𝔠 D𝔠 (f₀ + Λ x₀)) :
    HasFDerivAt (fun x ↦ 𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x))
      (quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠) x₀ := by
  have hΦ : HasFDerivAt (fun x : X ↦ f₀ + Λ x) Λ x₀ := (hasFDerivAt_const_add_iff f₀).2 (Λ.hasFDerivAt (x := x₀))
  have hB : HasFDerivAt (fun x ↦ 𝔅 (f₀ + Λ x)) (D𝔅.comp Λ) x₀ := h𝔅.comp x₀ hΦ
  have hC : HasFDerivAt (fun x ↦ 𝔠 (f₀ + Λ x)) (D𝔠.comp Λ) x₀ := h𝔠.comp x₀ hΦ
  have hBx := HasFDerivAt.clm_apply hB (hasFDerivAt_id x₀)
  have h := HasFDerivAt.add hBx hC
  have hEq : quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠 =
      (𝔅 (f₀ + Λ x₀)).comp (ContinuousLinearMap.id ℝ X) + (D𝔅.comp Λ).flip (id x₀) +
        D𝔠.comp Λ := by
    ext v
    rfl
  rw [hEq]
  exact h

/-- **CLOSE at an arbitrary zero.** Let `x₀` be a zero of the quasilinear feature section, with
`𝔅`, `𝔠` differentiable at the feature `f₀ + Λ x₀`, and suppose the derivative at `x₀` has
closed range and finite-dimensional kernel on which the readout `Λ` is injective. Then there
are `K, ρ > 0` such that every zero `x` with `‖Λ (x - x₀)‖ < ρ` satisfies
`‖x - x₀‖ ≤ K ‖Λ (x - x₀)‖`. -/
theorem exists_norm_sub_le_of_quasilinearFeature_zero [CompleteSpace X] [CompleteSpace Y]
    (𝔅 : Φ → X →L[ℝ] Y) (𝔠 : Φ → Y) (Λ : X →L[ℝ] Φ) (f₀ : Φ) (x₀ : X)
    {D𝔅 : Φ →L[ℝ] X →L[ℝ] Y} {D𝔠 : Φ →L[ℝ] Y}
    (h𝔅 : HasFDerivAt 𝔅 D𝔅 (f₀ + Λ x₀)) (h𝔠 : HasFDerivAt 𝔠 D𝔠 (f₀ + Λ x₀))
    (hzero : 𝔅 (f₀ + Λ x₀) x₀ + 𝔠 (f₀ + Λ x₀) = 0)
    (hclosed : IsClosed ((quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).range : Set Y))
    (hfinite : FiniteDimensional ℝ (quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker)
    (hinj : InjOn Λ ((quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker : Set X)) :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ x : X, 𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x) = 0 →
      ‖Λ (x - x₀)‖ < ρ → ‖x - x₀‖ ≤ K * ‖Λ (x - x₀)‖ := by
  set L := quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠 with hLdef
  obtain ⟨C, hC, hEst⟩ :=
    JainFirst.Analysis.exists_norm_le_mul_add_of_closedRange_finiteKer L Λ hclosed hfinite hinj
  set f₁ := f₀ + Λ x₀
  -- Taylor bounds at `f₁` with constant `1`, and closeness of the coefficient operator.
  have hB1 : ∀ᶠ f in 𝓝 f₁, ‖𝔅 f - 𝔅 f₁ - D𝔅 (f - f₁)‖ ≤ 1 * ‖f - f₁‖ :=
    h𝔅.isLittleO.bound one_pos
  have hc1 : ∀ᶠ f in 𝓝 f₁, ‖𝔠 f - 𝔠 f₁ - D𝔠 (f - f₁)‖ ≤ 1 * ‖f - f₁‖ :=
    h𝔠.isLittleO.bound one_pos
  have hBc : ∀ᶠ f in 𝓝 f₁, ‖𝔅 f - 𝔅 f₁‖ < 1 / (2 * C) := by
    have hcont : Tendsto (fun f ↦ ‖𝔅 f - 𝔅 f₁‖) (𝓝 f₁) (𝓝 0) := by
      have := (h𝔅.continuousAt.sub (continuousAt_const (y := 𝔅 f₁))).norm
      simpa using this.tendsto
    exact hcont.eventually (gt_mem_nhds (by positivity))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 ((hB1.and hc1).and hBc)
  refine ⟨2 * C * (‖x₀‖ + 2), by positivity, ρ, hρ, fun x hx hsmall ↦ ?_⟩
  set y := x - x₀
  have hf : f₀ + Λ x = f₁ + Λ y := by
    simp only [f₁, y, map_sub]
    abel
  have hdist : dist (f₀ + Λ x) f₁ < ρ := by
    rw [dist_eq_norm, hf, add_sub_cancel_left]
    exact hsmall
  obtain ⟨⟨hBt, hct⟩, hBs⟩ := hball hdist
  rw [hf, add_sub_cancel_left] at hBt hct
  rw [hf] at hBs hx
  -- The linearized equation for the difference.
  have hLy : L y = -((𝔅 (f₁ + Λ y) - 𝔅 f₁) y) - ((𝔅 (f₁ + Λ y) - 𝔅 f₁ - D𝔅 (Λ y)) x₀) -
      (𝔠 (f₁ + Λ y) - 𝔠 f₁ - D𝔠 (Λ y)) := by
    have hx' : x = x₀ + y := by simp [y]
    have h0 : 𝔅 f₁ x₀ + 𝔠 f₁ = 0 := hzero
    rw [hx', map_add] at hx
    have e1 : 𝔅 (f₁ + Λ y) x₀ + 𝔅 (f₁ + Λ y) y + 𝔠 (f₁ + Λ y) = 0 := hx
    calc L y = 𝔅 f₁ y + D𝔅 (Λ y) x₀ + D𝔠 (Λ y) := rfl
      _ = 𝔅 f₁ y + D𝔅 (Λ y) x₀ + D𝔠 (Λ y) -
            (𝔅 (f₁ + Λ y) x₀ + 𝔅 (f₁ + Λ y) y + 𝔠 (f₁ + Λ y)) + (𝔅 f₁ x₀ + 𝔠 f₁) := by
          rw [e1, h0, sub_zero, add_zero]
      _ = _ := by
          simp only [sub_apply]
          abel
  have hbound : ‖L y‖ ≤ ‖𝔅 (f₁ + Λ y) - 𝔅 f₁‖ * ‖y‖ + ‖Λ y‖ * ‖x₀‖ + ‖Λ y‖ := by
    rw [hLy]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg]
      exact (𝔅 (f₁ + Λ y) - 𝔅 f₁).le_opNorm y
    · exact ((𝔅 (f₁ + Λ y) - 𝔅 f₁ - D𝔅 (Λ y)).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (by simpa using hBt) (norm_nonneg _))
    · simpa using hct
  have hest := hEst y
  have hhalf : C * (‖𝔅 (f₁ + Λ y) - 𝔅 f₁‖ * ‖y‖) ≤ ‖y‖ / 2 := by
    have h1 : C * ‖𝔅 (f₁ + Λ y) - 𝔅 f₁‖ ≤ 1 / 2 := by
      have := mul_lt_mul_of_pos_left hBs hC
      rw [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at this
      exact this.le
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
    nlinarith [this]
  have hΛ := norm_nonneg (Λ y)
  have hx0 := norm_nonneg x₀
  nlinarith [mul_le_mul_of_nonneg_left hbound hC.le]

/-- **CLOSE, sequential form.** Under the hypotheses of
`exists_norm_sub_le_of_quasilinearFeature_zero`, zeros whose readouts converge to the readout
of `x₀` converge to `x₀` in the Banach norm. -/
theorem tendsto_of_quasilinearFeature_zero [CompleteSpace X] [CompleteSpace Y]
    (𝔅 : Φ → X →L[ℝ] Y) (𝔠 : Φ → Y) (Λ : X →L[ℝ] Φ) (f₀ : Φ) (x₀ : X)
    {D𝔅 : Φ →L[ℝ] X →L[ℝ] Y} {D𝔠 : Φ →L[ℝ] Y}
    (h𝔅 : HasFDerivAt 𝔅 D𝔅 (f₀ + Λ x₀)) (h𝔠 : HasFDerivAt 𝔠 D𝔠 (f₀ + Λ x₀))
    (hzero : 𝔅 (f₀ + Λ x₀) x₀ + 𝔠 (f₀ + Λ x₀) = 0)
    (hclosed : IsClosed ((quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).range : Set Y))
    (hfinite : FiniteDimensional ℝ (quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker)
    (hinj : InjOn Λ ((quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker : Set X))
    {α : Type*} {l : Filter α} (x : α → X)
    (hx : ∀ᶠ a in l, 𝔅 (f₀ + Λ (x a)) (x a) + 𝔠 (f₀ + Λ (x a)) = 0)
    (hread : Tendsto (fun a ↦ Λ (x a)) l (𝓝 (Λ x₀))) :
    Tendsto x l (𝓝 x₀) := by
  obtain ⟨K, hK, ρ, hρ, hle⟩ := exists_norm_sub_le_of_quasilinearFeature_zero 𝔅 𝔠 Λ f₀ x₀
    h𝔅 h𝔠 hzero hclosed hfinite hinj
  have hr : Tendsto (fun a ↦ ‖Λ (x a - x₀)‖) l (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hread)
    simpa only [map_sub] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ a in l, ‖x a - x₀‖ ≤ K * ‖Λ (x a - x₀)‖ := by
    filter_upwards [hx, hr.eventually (gt_mem_nhds hρ)] with a ha hsm
    exact hle (x a) ha hsm
  have hlim : Tendsto (fun a ↦ K * ‖Λ (x a - x₀)‖) l (𝓝 0) := by
    simpa using hr.const_mul K
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev hlim

end JainFirst.Unconditional.Polygon.Close
