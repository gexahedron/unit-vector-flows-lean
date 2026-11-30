module

public import JainFirst.Unconditional.Polygon.Recover.QuasilinearFactor
public import JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart
public import JainFirst.NativeInterface.PolygonValueTubeInjective

/-!
# Smallness of nearby zeros of the native chart (package R3) and value-region membership (2e)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, §3.3 and Appendix B
(near a zero whose linearization is Fredholm, the zeros of the nonlinear section are controlled
in the Banach norm by their `C⁰` values and the parameters); Seidel, *Fukaya categories and
Picard–Lefschetz theory*, §9 (the Hamiltonian perturbation parameter enters the section
linearly: `polygonAffineParameterSection_add_right`).

Generic (any joint polygon section `polygonAffineParameterSection … (polygonSpatialSection …)`):
* `exists_norm_sub_le_of_affineSection_zero`: at a zero `x₀` (seed `a₀`) whose state derivative is
  Fredholm, with injective feature read `Λ`, there are `K, ρ > 0` with
  `‖q - x₀‖ ≤ K (‖Λ (q - x₀)‖ + ‖a' - a₀‖)` for every zero `(a', q)` with `‖Λ (q - x₀)‖ < ρ`
  (quasilinear factorization `polygonAffineParameterSection_eq_quasilinear`, the residual estimate
  `exists_norm_sub_le_of_quasilinearFeature`, and continuity of the parameter operator).
* `exists_mem_spatialRegion`: a state whose features are close to those of a point of the region
  lies in the region.

For the literal native chart `c : SelectedNativeChart …` (centre zero `c.model.centre_zero`, Fredholm
state derivative from `c.regular` at the centre, `PolygonValueTube.read_injective`):
* **`SelectedNativeChart.exists_norm_le_of_zero`**: `∃ K ρ > 0, ∀ param b, c.model.sectionMap (param, b) = 0 →
  ‖b.2 - p₀‖ + ‖c.model.T.read b.1‖ < ρ → ‖b.1‖ ≤ K (‖T.read b.1‖ + ‖b.2 - p₀‖ + ‖param - a‖)`.
* **`SelectedLocalModel.exists_mem_region`** (2e): `∃ ε > 0, ∀ b, ‖b.2 - p₀‖ + ‖T.read b.1‖ < ε → b ∈ M.region`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 4

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.NativeInterface

section Generic

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : d.surface →ᵇ Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] (d.surface →ᵇ Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

/-- **States with features near a region point lie in the region.** -/
theorem exists_mem_spatialRegion {U : Set (P × Z)} (hU : IsOpen U)
    {x₀ : (↥(PolygonW1p S d F p)) × P} (hx₀ : x₀ ∈ polygonSpatialRegion S d p F background read U) :
    ∃ ε > (0 : ℝ), ∀ q : (↥(PolygonW1p S d F p)) × P,
      ‖spatialFeatureRead S d p F read (q - x₀)‖ < ε →
        q ∈ polygonSpatialRegion S d p F background read U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_boundedCompositionDomain (α := d.surface) hU)
    _ hx₀
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  apply hball
  rw [mem_ball, dist_eq_norm]
  change ‖relativeJetFeatures background read q - relativeJetFeatures background read x₀‖ < ε
  rw [relativeJetFeatures_eq_base_add, relativeJetFeatures_eq_base_add, add_sub_add_left_eq_sub,
    ← map_sub]
  exact hq

/-- **Smallness of nearby zeros of a joint native polygon section.** -/
theorem exists_norm_sub_le_of_affineSection_zero [CompleteSpace V]
    {A : P × Z → (V × V × V) →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V} {U : Set (P × Z)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hC : ContDiffOn ℝ ∞ C U)
    {HC : P × Z → Y →L[ℝ] (ℝ →L[ℝ] V)} {D : Set (P × Z)} (hD : IsOpen D)
    (hHC : ContDiffOn ℝ ∞ HC D) (a₀ : Y) (x₀ : (↥(PolygonW1p S d F p)) × P)
    (hmemU : relativeJetFeatures background read x₀ ∈ boundedCompositionDomain U)
    (hmemD : relativeJetFeatures background read x₀ ∈ boundedCompositionDomain D)
    (hzero : polygonAffineParameterSection S d p F background read window hHC.continuousOn
      (polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn)
      (a₀, x₀) = 0)
    (hF : (fderiv ℝ (fun q : (↥(PolygonW1p S d F p)) × P ↦ polygonAffineParameterSection S d p F background read window
      hHC.continuousOn (polygonSpatialSection S d p F background read window A C U hA.continuousOn
        hC.continuousOn) (a₀, q)) x₀).IsFredholm)
    (hinj : Injective (spatialFeatureRead (P := P) S d p F read)) :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (a' : Y) (q : (↥(PolygonW1p S d F p)) × P),
      polygonAffineParameterSection S d p F background read window hHC.continuousOn
        (polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn)
        (a', q) = 0 →
      ‖spatialFeatureRead S d p F read (q - x₀)‖ < ρ →
      ‖q - x₀‖ ≤ K * (‖spatialFeatureRead S d p F read (q - x₀)‖ + ‖a' - a₀‖) := by
  classical
  set Λf := spatialFeatureRead (P := P) S d p F read with hΛf
  set f₀ := spatialFeatureBase (P := P) d background with hf₀
  set sect := polygonAffineParameterSection S d p F background read window hHC.continuousOn
    (polygonSpatialSection S d p F background read window A C U hA.continuousOn hC.continuousOn)
    with hsect
  let 𝔅 : (d.surface →ᵇ (P × Z)) → ((↥(PolygonW1p S d F p)) × P) →L[ℝ] PolygonLp (V := V) S p :=
    fun φ ↦ spatialCoefficientCLM (P := P) S d p F (boundedOpenComposition A U hA.continuousOn φ)
  let 𝔠 : Y → (d.surface →ᵇ (P × Z)) → PolygonLp (V := V) S p := fun a' φ ↦
    spatialWindowCLM (V := V) S d p window (boundedOpenComposition C U hC.continuousOn φ) +
      spatialParameterCLM (V := V) S d p window a' (boundedOpenComposition HC D hHC.continuousOn φ)
  have hsec : ∀ a' q, sect (a', q) = 𝔅 (f₀ + Λf q) q + 𝔠 a' (f₀ + Λf q) := fun a' q ↦
    polygonAffineParameterSection_eq_quasilinear S d p F background read window A C U
      hA.continuousOn hC.continuousOn hHC.continuousOn a' q
  have hf₁ : f₀ + Λf x₀ = relativeJetFeatures background read x₀ :=
    (relativeJetFeatures_eq_base_add S d p F background read x₀).symm
  have hbU : HasFDerivAt (boundedOpenComposition (α := d.surface) A U hA.continuousOn)
      (fderiv ℝ (boundedOpenComposition (α := d.surface) A U hA.continuousOn) (f₀ + Λf x₀))
      (f₀ + Λf x₀) := by
    rw [hf₁]
    exact (((contDiffOn_boundedOpenComposition hU hA).contDiffAt
      ((isOpen_boundedCompositionDomain hU).mem_nhds hmemU)).differentiableAt (by simp)).hasFDerivAt
  have hbC : HasFDerivAt (boundedOpenComposition (α := d.surface) C U hC.continuousOn)
      (fderiv ℝ (boundedOpenComposition (α := d.surface) C U hC.continuousOn) (f₀ + Λf x₀))
      (f₀ + Λf x₀) := by
    rw [hf₁]
    exact (((contDiffOn_boundedOpenComposition hU hC).contDiffAt
      ((isOpen_boundedCompositionDomain hU).mem_nhds hmemU)).differentiableAt (by simp)).hasFDerivAt
  have hbH : HasFDerivAt (boundedOpenComposition (α := d.surface) HC D hHC.continuousOn)
      (fderiv ℝ (boundedOpenComposition (α := d.surface) HC D hHC.continuousOn) (f₀ + Λf x₀))
      (f₀ + Λf x₀) := by
    rw [hf₁]
    exact (((contDiffOn_boundedOpenComposition hD hHC).contDiffAt
      ((isOpen_boundedCompositionDomain hD).mem_nhds hmemD)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨D𝔅, h𝔅⟩ : ∃ D𝔅, HasFDerivAt 𝔅 D𝔅 (f₀ + Λf x₀) :=
    ⟨_, (spatialCoefficientCLM (P := P) S d p F).hasFDerivAt.comp (f₀ + Λf x₀) hbU⟩
  obtain ⟨D𝔠, h𝔠⟩ : ∃ D𝔠, HasFDerivAt (𝔠 a₀) D𝔠 (f₀ + Λf x₀) :=
    ⟨_, ((spatialWindowCLM (V := V) S d p window).hasFDerivAt.comp (f₀ + Λf x₀) hbC).add
      ((spatialParameterCLM (V := V) S d p window a₀).hasFDerivAt.comp (f₀ + Λf x₀) hbH)⟩
  have hzero' : 𝔅 (f₀ + Λf x₀) x₀ + 𝔠 a₀ (f₀ + Λf x₀) = 0 := by
    rw [← hsec]
    exact hzero
  have hL := Close.hasFDerivAt_quasilinearFeature 𝔅 (𝔠 a₀) Λf f₀ x₀ h𝔅 h𝔠
  have hfun : (fun q ↦ sect (a₀, q)) = fun q ↦ 𝔅 (f₀ + Λf q) q + 𝔠 a₀ (f₀ + Λf q) :=
    funext fun q ↦ hsec a₀ q
  have hFL : (Close.quasilinearFeatureDerivative 𝔅 Λf f₀ x₀ D𝔅 D𝔠).IsFredholm := by
    rw [← hL.fderiv, ← hfun]
    exact hF
  obtain ⟨K₀, hK₀, ρ₀, hρ₀, hest⟩ := exists_norm_sub_le_of_quasilinearFeature 𝔅 (𝔠 a₀) Λf f₀ x₀
    h𝔅 h𝔠 hzero' hFL.isClosed_range hFL.finite_ker (hinj.injOn)
  -- the parameter operator is bounded near the centre features
  let Kp : (d.surface →ᵇ (P × Z)) → Y →L[ℝ] PolygonLp (V := V) S p := fun φ ↦
    spatialParameterField (V := V) S d p window (boundedOpenComposition HC D hHC.continuousOn φ)
  have hKp : ContinuousAt Kp (f₀ + Λf x₀) :=
    (spatialParameterField (V := V) S d p window).continuous.continuousAt.comp hbH.continuousAt
  obtain ⟨ρ₁, hρ₁, hKpb⟩ := Metric.continuousAt_iff.1 hKp 1 one_pos
  refine ⟨K₀ * (‖Kp (f₀ + Λf x₀)‖ + 1), by positivity, min ρ₀ ρ₁, lt_min hρ₀ hρ₁,
    fun a' q hq hsmall ↦ ?_⟩
  have hdist : dist (f₀ + Λf q) (f₀ + Λf x₀) < ρ₁ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact hsmall.trans_le (min_le_right _ _)
  have hKq : ‖Kp (f₀ + Λf q)‖ ≤ ‖Kp (f₀ + Λf x₀)‖ + 1 := by
    have h := hKpb hdist
    rw [dist_eq_norm] at h
    have := norm_le_insert' (Kp (f₀ + Λf q)) (Kp (f₀ + Λf x₀))
    linarith
  -- the residual at the centre seed is the parameter term
  have hres : 𝔅 (f₀ + Λf q) q + 𝔠 a₀ (f₀ + Λf q) = -(Kp (f₀ + Λf q) (a' - a₀)) := by
    have h1 := hsec a' q
    rw [hq] at h1
    have h2 : 𝔠 a' (f₀ + Λf q) = 𝔠 a₀ (f₀ + Λf q) + Kp (f₀ + Λf q) (a' - a₀) := by
      simp only [𝔠, Kp, spatialParameterCLM, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, map_sub]
      abel
    rw [h2] at h1
    have h3 : 𝔅 (f₀ + Λf q) q + 𝔠 a₀ (f₀ + Λf q) + Kp (f₀ + Λf q) (a' - a₀) = 0 := by
      rw [add_assoc]
      exact h1.symm
    exact eq_neg_of_add_eq_zero_left h3
  have hmain := hest q (hsmall.trans_le (min_le_left _ _))
  rw [hres, norm_neg] at hmain
  have hKa : ‖Kp (f₀ + Λf q) (a' - a₀)‖ ≤ (‖Kp (f₀ + Λf x₀)‖ + 1) * ‖a' - a₀‖ :=
    ((Kp (f₀ + Λf q)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hKq (norm_nonneg _))
  have hn1 : 1 ≤ ‖Kp (f₀ + Λf x₀)‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
  calc ‖q - x₀‖ ≤ K₀ * (‖Λf (q - x₀)‖ + ‖Kp (f₀ + Λf q) (a' - a₀)‖) := hmain
    _ ≤ K₀ * ((‖Kp (f₀ + Λf x₀)‖ + 1) * ‖Λf (q - x₀)‖ +
          (‖Kp (f₀ + Λf x₀)‖ + 1) * ‖a' - a₀‖) := by
        apply mul_le_mul_of_nonneg_left _ hK₀.le
        have : ‖Λf (q - x₀)‖ ≤ (‖Kp (f₀ + Λf x₀)‖ + 1) * ‖Λf (q - x₀)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) hn1
        linarith
    _ = K₀ * (‖Kp (f₀ + Λf x₀)‖ + 1) * (‖Λf (q - x₀)‖ + ‖a' - a₀‖) := by ring

end Generic

section Chart

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.isOpen_modelDomain (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    IsOpen (modelDomain (n := n) (E := E) M.base M.r) :=
  (M.isOpen_base.prod isOpen_ball).preimage contDiff_graphPolygonSectionReassociate.continuous

/-- The feature read of the model is bounded by the domain parameter and the value read. -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.norm_featureRead_le (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (b : M.W × (Fin (n - 2) → ℝ)) :
    ‖spatialFeatureRead (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val 4
        (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
        (graphPolygonSectionRead hn d₀ (selectedWeight G φ) 4
          (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
          (PolygonValueTube.read M.T)) b‖ ≤ ‖b.2‖ + ‖M.T.read b.1‖ := by
  refine (norm_spatialFeatureRead_le _ _ _ _ _ b).trans (add_le_add le_rfl ?_)
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun w ↦ ?_
  rw [graphPolygonSectionRead_apply, Prod.norm_def, norm_zero]
  exact max_le (norm_nonneg _) ((M.T.read b.1).norm_coe_le_norm w)

/-- The feature read of the model is injective (`PolygonValueTube.read_injective`). -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.featureRead_injective (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    Injective (spatialFeatureRead (P := Fin (n - 2) → ℝ)
      (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val 4
        (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
        (graphPolygonSectionRead hn d₀ (selectedWeight G φ) 4
          (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
          (PolygonValueTube.read M.T))) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  intro b hb
  have hw : (0 : ℂ) ∈ d₀.val.surface :=
    DiscBoundaryExpansion.openDisc_subset_surface d₀.val (by simp [Floer.openDisc])
  have hz := congrArg (fun f ↦ f ⟨0, hw⟩) hb
  simp only [spatialFeatureRead, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    constantParameterFeature_apply, FunLike.coe_zero, Pi.zero_apply] at hz
  have h2 : b.2 = 0 := congrArg Prod.fst hz
  have hread : M.T.read b.1 = 0 := by
    refine BoundedContinuousFunction.ext fun w ↦ ?_
    have hzw := congrArg (fun f ↦ f w) hb
    simp only [spatialFeatureRead, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      constantParameterFeature_apply, FunLike.coe_zero, Pi.zero_apply,
      graphPolygonSectionRead_apply] at hzw
    have := congrArg (fun q ↦ q.2.2) hzw
    simpa using this
  have h1 : b.1 = 0 := (PolygonValueTube.read_injective M.T
    (harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ))) (hread.trans (map_zero _).symm)
  exact Prod.ext h1 h2

/-- **(2e) Value-region membership**: states whose domain parameter and values are close to the
centre lie in the region of the model. -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel.exists_mem_region (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ ε > (0 : ℝ), ∀ b : M.W × (Fin (n - 2) → ℝ),
      ‖b.2 - harmonicNormalizedSourceCenter hn d₀‖ + ‖M.T.read b.1‖ < ε → b ∈ M.region := by
  obtain ⟨ε, hε, h⟩ := exists_mem_spatialRegion _ _ _ _ _ _ M.isOpen_modelDomain M.centre_mem
  refine ⟨ε, hε, fun b hb ↦ h b ?_⟩
  refine lt_of_le_of_lt (M.norm_featureRead_le _) ?_
  simpa using hb

/-- **(R3) Smallness of nearby zeros of the native chart.** -/
theorem _root_.JainFirst.Unconditional.Polygon.Capping.SelectedNativeChart.exists_norm_le_of_zero (c : SelectedNativeChart G φ a hn X d₀ x z u) :
    ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (param : Λ) (b : c.model.W × (Fin (n - 2) → ℝ)),
      c.model.sectionMap (param, b) = 0 →
      ‖b.2 - harmonicNormalizedSourceCenter hn d₀‖ + ‖c.model.T.read b.1‖ < ρ →
      ‖b.1‖ ≤ K * (‖c.model.T.read b.1‖ + ‖b.2 - harmonicNormalizedSourceCenter hn d₀‖ +
        ‖param - a‖) := by
  set M := c.model with hM
  set x₀ : M.W × (Fin (n - 2) → ℝ) := (0, harmonicNormalizedSourceCenter hn d₀) with hx₀
  obtain ⟨hCD, -, hFred, -⟩ := c.regular (a, x₀) c.centre_mem_U
  have hderiv : fderiv ℝ (fun q ↦ M.sectionMap (a, q)) x₀ =
      (fderiv ℝ M.sectionMap (a, x₀)).comp (ContinuousLinearMap.inr ℝ Λ (M.W × (Fin (n - 2) → ℝ))) :=
    ((hCD.differentiableAt (by simp)).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right a x₀)).fderiv
  obtain ⟨K, hK, ρ, hρ, hest⟩ := exists_norm_sub_le_of_affineSection_zero
    (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val 4
    (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
    (graphPolygonSectionBackground (E := E) hn d₀ M.j)
    (graphPolygonSectionRead hn d₀ (selectedWeight G φ) 4
      (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) M.A u.onSide)
      (PolygonValueTube.read M.T)) M.window
    M.isOpen_modelDomain M.h₀ M.h₁ M.isOpen_modelDomain M.hH₁ a x₀ M.centre_mem M.centre_mem
    M.centre_zero (by rw [hderiv]; exact hFred) M.featureRead_injective
  refine ⟨K * 2, by positivity, ρ, hρ, fun param b hb hsmall ↦ ?_⟩
  have hΛ := M.norm_featureRead_le (b - x₀)
  simp only [Prod.fst_sub, Prod.snd_sub, hx₀, sub_zero] at hΛ
  have h := hest param b hb (lt_of_le_of_lt hΛ hsmall)
  have hb1 : ‖b.1‖ ≤ ‖b - x₀‖ := by
    have := norm_fst_le (b - x₀)
    simpa [hx₀] using this
  have h' := h.trans (mul_le_mul_of_nonneg_left (add_le_add hΛ le_rfl) hK.le)
  have h0 : 0 ≤ ‖M.T.read b.1‖ + ‖b.2 - harmonicNormalizedSourceCenter hn d₀‖ + ‖param - a‖ :=
    by positivity
  nlinarith [hb1, h']

end Chart

end JainFirst.Unconditional.Polygon.Recover
