module

public import JainFirst.Unconditional.Polygon.Close.QuasilinearClose
public import JainFirst.NativeInterface.PolygonAffineParameterSection
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Unconditional.Polygon.Close.QuasilinearClose
import all JainFirst.NativeInterface.PolygonAffineParameterSection

/-!
# The quasilinear feature factorization of the native polygon sections (package R3, part 1)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.1–3.3 and
Appendix B (the nonlinear Cauchy–Riemann section in the exponential chart has the form
`x ↦ 𝔅(f(x)) x + 𝔠(f(x))` with coefficients depending only on the `C⁰` values `f(x)` of the
state; the elliptic estimate `‖x - x₀‖ ≤ K(‖x - x₀‖_{C⁰} + ‖F(x)‖)` near a zero `x₀` whose
linearization is Fredholm); Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9
(domain-dependent Hamiltonian perturbations enter linearly).

* `exists_norm_sub_le_of_quasilinearFeature`: the estimate of
  `Close.exists_norm_sub_le_of_quasilinearFeature_zero` with a residual: for every `x` with
  `‖Λ(x - x₀)‖ < ρ`, `‖x - x₀‖ ≤ K (‖Λ(x - x₀)‖ + ‖𝔅(f₀ + Λx) x + 𝔠(f₀ + Λx)‖)`.
* `spatialFeatureRead`, `spatialFeatureBase`: `relativeJetFeatures background read q =
  spatialFeatureBase + spatialFeatureRead q` (the features are affine in the state).
* `spatialCoefficientCLM`: the bounded coefficient field acting on the weighted jet, as a
  continuous linear map of the coefficient field.
* **`polygonAffineParameterSection_eq_quasilinear`**: the literal joint section
  `polygonAffineParameterSection … (polygonSpatialSection …)` at a fixed seed `a₀` is
  `𝔅(f₀ + Λq) q + 𝔠(f₀ + Λq)` with `𝔅 f = spatialCoefficientCLM (boundedOpenComposition A U f)`
  and `𝔠 f = E⁻¹(window term) + (parameter term at a₀)` (the feature factorization listed as open
  in `research/agents/gate2_lift/STATE.md`, gate2-close C.4(c)).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 4

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.NativeInterface

section Residual

variable {X Y Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **The quasilinear estimate with a residual.** Under the hypotheses of
`Close.exists_norm_sub_le_of_quasilinearFeature_zero`, every `x` whose readout is close to that of
the zero `x₀` satisfies `‖x - x₀‖ ≤ K (‖Λ (x - x₀)‖ + ‖𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x)‖)`. -/
theorem exists_norm_sub_le_of_quasilinearFeature [CompleteSpace X] [CompleteSpace Y]
    (𝔅 : Φ → X →L[ℝ] Y) (𝔠 : Φ → Y) (Λ : X →L[ℝ] Φ) (f₀ : Φ) (x₀ : X)
    {D𝔅 : Φ →L[ℝ] X →L[ℝ] Y} {D𝔠 : Φ →L[ℝ] Y}
    (h𝔅 : HasFDerivAt 𝔅 D𝔅 (f₀ + Λ x₀)) (h𝔠 : HasFDerivAt 𝔠 D𝔠 (f₀ + Λ x₀))
    (hzero : 𝔅 (f₀ + Λ x₀) x₀ + 𝔠 (f₀ + Λ x₀) = 0)
    (hclosed : IsClosed ((Close.quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).range : Set Y))
    (hfinite : FiniteDimensional ℝ (Close.quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker)
    (hinj : InjOn Λ ((Close.quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠).ker : Set X)) :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ x : X, ‖Λ (x - x₀)‖ < ρ →
      ‖x - x₀‖ ≤ K * (‖Λ (x - x₀)‖ + ‖𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x)‖) := by
  set L := Close.quasilinearFeatureDerivative 𝔅 Λ f₀ x₀ D𝔅 D𝔠 with hLdef
  obtain ⟨C, hC, hEst⟩ :=
    JainFirst.Analysis.exists_norm_le_mul_add_of_closedRange_finiteKer L Λ hclosed hfinite hinj
  set f₁ := f₀ + Λ x₀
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
  refine ⟨2 * C * (‖x₀‖ + 2), by positivity, ρ, hρ, fun x hsmall ↦ ?_⟩
  set y := x - x₀
  set e := 𝔅 (f₀ + Λ x) x + 𝔠 (f₀ + Λ x) with he
  have hf : f₀ + Λ x = f₁ + Λ y := by
    simp only [f₁, y, map_sub]
    abel
  have hdist : dist (f₀ + Λ x) f₁ < ρ := by
    rw [dist_eq_norm, hf, add_sub_cancel_left]
    exact hsmall
  obtain ⟨⟨hBt, hct⟩, hBs⟩ := hball hdist
  rw [hf, add_sub_cancel_left] at hBt hct
  rw [hf] at hBs
  have hLy : L y = -((𝔅 (f₁ + Λ y) - 𝔅 f₁) y) - ((𝔅 (f₁ + Λ y) - 𝔅 f₁ - D𝔅 (Λ y)) x₀) -
      (𝔠 (f₁ + Λ y) - 𝔠 f₁ - D𝔠 (Λ y)) + e := by
    have hx' : x = x₀ + y := by simp [y]
    have h0 : 𝔅 f₁ x₀ + 𝔠 f₁ = 0 := hzero
    have e1 : e = 𝔅 (f₁ + Λ y) x₀ + 𝔅 (f₁ + Λ y) y + 𝔠 (f₁ + Λ y) := by
      rw [he, hf, hx', map_add]
    calc L y = 𝔅 f₁ y + D𝔅 (Λ y) x₀ + D𝔠 (Λ y) := rfl
      _ = 𝔅 f₁ y + D𝔅 (Λ y) x₀ + D𝔠 (Λ y) -
            (𝔅 (f₁ + Λ y) x₀ + 𝔅 (f₁ + Λ y) y + 𝔠 (f₁ + Λ y)) + (𝔅 f₁ x₀ + 𝔠 f₁) + e := by
          rw [← e1, h0]
          abel
      _ = _ := by
          simp only [sub_apply]
          abel
  have hbound : ‖L y‖ ≤ ‖𝔅 (f₁ + Λ y) - 𝔅 f₁‖ * ‖y‖ + ‖Λ y‖ * ‖x₀‖ + ‖Λ y‖ + ‖e‖ := by
    rw [hLy]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)) le_rfl)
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
  have he0 := norm_nonneg e
  have hy0 := norm_nonneg y
  have hmain : ‖y‖ ≤ 2 * C * (‖Λ y‖ * ‖x₀‖ + 2 * ‖Λ y‖ + ‖e‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hbound hC.le]
  calc ‖y‖ ≤ 2 * C * (‖Λ y‖ * ‖x₀‖ + 2 * ‖Λ y‖ + ‖e‖) := hmain
    _ ≤ 2 * C * (‖x₀‖ + 2) * (‖Λ y‖ + ‖e‖) := by nlinarith [mul_nonneg hC.le hx0]

end Residual

section Factor

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : d.surface →ᵇ Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] (d.surface →ᵇ Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

set_option quotPrecheck false in
local notation "W" => (↥(PolygonW1p S d F p))
local notation "ν" => polygonSurfaceMeasure S d
local notation "Target" => PolygonLp (V := V) S p

/-- The linear part of the features: `q ↦ (q.2, read q.1)` as a constant-parameter field. -/
def spatialFeatureRead : (W × P) →L[ℝ] (d.surface →ᵇ (P × Z)) :=
  constantParameterFeature.comp
    ((ContinuousLinearMap.snd ℝ W P).prod (read.comp (ContinuousLinearMap.fst ℝ W P)))

/-- The constant part of the features. -/
def spatialFeatureBase : d.surface →ᵇ (P × Z) := constantParameterFeature ((0 : P), background)

theorem relativeJetFeatures_eq_base_add (q : W × P) :
    relativeJetFeatures background read q =
      spatialFeatureBase d background + spatialFeatureRead S d p F read q := by
  ext z
  · simp [spatialFeatureBase, spatialFeatureRead, relativeJetFeatures]
  · simp [spatialFeatureBase, spatialFeatureRead, relativeJetFeatures]

theorem norm_spatialFeatureRead_le (q : W × P) :
    ‖spatialFeatureRead S d p F read q‖ ≤ ‖q.2‖ + ‖read q.1‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
  simp only [spatialFeatureRead, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', constantParameterFeature_apply,
    Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _) |>.trans' ((read q.1).norm_coe_le_norm z))

/-- The jet coefficient operator: a bounded coefficient field acting on the weighted jet of the
state, as a continuous linear map of the coefficient field. -/
def spatialCoefficientCLM :
    (d.surface →ᵇ ((V × V × V) →L[ℝ] V)) →L[ℝ] (W × P) →L[ℝ] Target :=
  let opM := (Lp.operatorMultiplication (𝕜 := ℝ) (μ := ν) p).comp
    (BoundedContinuousFunction.toLpTop ν ℝ (E := (V × V × V) →L[ℝ] V))
  let Einv : Lp V p ν →L[ℝ] Target :=
    (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J : (W × P) →L[ℝ] Lp (V × V × V) p ν :=
    (polygonSurfaceJet S d p F).comp (ContinuousLinearMap.fst ℝ W P)
  ((ContinuousLinearMap.compL ℝ (W × P) (Lp (V × V × V) p ν) Target).flip J).comp
    ((ContinuousLinearMap.compL ℝ (Lp (V × V × V) p ν) (Lp V p ν) Target Einv).comp opM)

theorem spatialCoefficientCLM_apply (G : d.surface →ᵇ ((V × V × V) →L[ℝ] V)) (q : W × P) :
    spatialCoefficientCLM S d p F G q =
      (polygonSurfaceLpEquiv (V := V) S d p).symm
        (applyWeightedCoefficient (polygonSurfaceJet S d p F q.1) G) := by
  unfold spatialCoefficientCLM applyWeightedCoefficient
  rfl

/-- The window coefficient term as a continuous linear map of the coefficient field. -/
def spatialWindowCLM : (d.surface →ᵇ (ℝ →L[ℝ] V)) →L[ℝ] Target :=
  (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (applyWeightedCoefficient window)

/-- The weighted parameter field (the same composite as the private
`polygonWeightedParameterField` of `PolygonAffineParameterSection`). -/
def spatialParameterField :
    (d.surface →ᵇ (Y →L[ℝ] (ℝ →L[ℝ] V))) →L[ℝ] Y →L[ℝ] Target :=
  let E := (polygonSurfaceLpEquiv (V := V) S d p).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := E.comp (applyWeightedCoefficient window)
  let R := polygonConstantParameterField d.surface Y
  ((ContinuousLinearMap.compL ℝ Y (d.surface →ᵇ (ℝ →L[ℝ] V)) Target) L).comp
    (((ContinuousLinearMap.compL ℝ Y (d.surface →ᵇ Y) (d.surface →ᵇ (ℝ →L[ℝ] V))).flip R).comp
      BoundedContinuousFunction.applyCLM)

/-- The parameter term at a fixed seed, as a continuous linear map of its coefficient field. -/
def spatialParameterCLM (a₀ : Y) :
    (d.surface →ᵇ (Y →L[ℝ] (ℝ →L[ℝ] V))) →L[ℝ] Target :=
  (ContinuousLinearMap.apply ℝ Target a₀).comp (spatialParameterField S d p window)

variable [ProperSpace Z] [ProperSpace P]

/-- **The quasilinear feature factorization of the joint native section at a fixed seed.** -/
theorem polygonAffineParameterSection_eq_quasilinear
    (A : P × Z → (V × V × V) →L[ℝ] V) (C : P × Z → ℝ →L[ℝ] V) (U : Set (P × Z))
    (hA : ContinuousOn A U) (hC : ContinuousOn C U)
    {HC : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {D : Set (P × Z)} (hHC : ContinuousOn HC D)
    (a₀ : Y) (q : W × P) :
    polygonAffineParameterSection S d p F background read window hHC
        (polygonSpatialSection S d p F background read window A C U hA hC) (a₀, q) =
      spatialCoefficientCLM S d p F (boundedOpenComposition A U hA
          (spatialFeatureBase d background + spatialFeatureRead S d p F read q)) q +
        (spatialWindowCLM S d p window (boundedOpenComposition C U hC
            (spatialFeatureBase d background + spatialFeatureRead S d p F read q)) +
          spatialParameterCLM S d p window a₀ (boundedOpenComposition HC D hHC
            (spatialFeatureBase d background + spatialFeatureRead S d p F read q))) := by
  rw [← relativeJetFeatures_eq_base_add]
  unfold polygonAffineParameterSection polygonParameterOperator polygonSpatialSection
  simp only [spatialCoefficientCLM_apply, spatialWindowCLM, spatialParameterCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_add, add_assoc]
  rfl

end Factor

end JainFirst.Unconditional.Polygon.Recover
