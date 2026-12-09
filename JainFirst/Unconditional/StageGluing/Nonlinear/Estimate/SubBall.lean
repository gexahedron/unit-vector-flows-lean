module

public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.StripGluingQuasilinear

/-!
# Quadratic remainder estimate on a sub-ball of a spatial strip tube

Package N1c of `research/agents/stage_gluing/nl/PLAN.md`. The generic estimate
`JainFirst.NativeInterface.V2.SpatialStripTube.norm_spatialRemainder_sub_le`
(`JainFirst/Floer/V4/PairExistence/SpatialStripQuadratic.lean`) asks for fibre Lipschitz bounds of
the two actual coefficient maps on the whole tube ball `ball 0 T.radius` and at every point of the
plane. The variant below needs them only at points of the open strip (the section is an element of
`L⁴` of the open strip) and only on the fibre ball `ball 0 r` reached by the source ball of radius
`ρ` through the actual value reader, `C ρ < r` with `‖T.fullBoundedValue‖ ≤ C`. The proof is the
same pointwise computation.

We also record the three formal facts used to pass from the section to the restored (offset)
equation: the source ball lies in the coordinate region once `C ρ < T.radius`, the remainder of the
offset equation equals that of the section, and the derivative of the offset equation at the centre
is the actual spatial linearization.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Nonlinear.Estimate

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The source ball of radius `ρ` lies in the actual coordinate region of the tube as soon as
`C ρ < T.radius` for a bound `C` of the value reader. -/
theorem closedBall_subset_region_of_value_norm {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
    [ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) {ρ C : ℝ}
    (hValue : ‖T.fullBoundedValue‖ ≤ C) (hρ : C * ρ < T.radius) :
    closedBall (0 : StripW1p δ planes 4) ρ ⊆ T.region := by
  intro x hx
  have hx' : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hC : 0 ≤ C := T.fullBoundedValue.opNorm_nonneg.trans hValue
  rw [T.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff]
  calc ‖T.fullBoundedValue x‖ ≤ ‖T.fullBoundedValue‖ * ‖x‖ := T.fullBoundedValue.le_opNorm x
    _ ≤ C * ρ := mul_le_mul hValue hx' (norm_nonneg _) hC
    _ < T.radius := hρ

/-- The remainder of the restored (offset) equation equals the remainder of the section, for any
linear operator. -/
theorem remainder_spatialOffsetSection {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : StripLp (E := E) 4) (D : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (b : StripW1p δ planes 4) :
    remainder (T.spatialOffsetSection background U hU G F hG hF e) D b =
      remainder (T.spatialSection background U hU G F hG hF) D b := by
  unfold remainder SpatialStripTube.spatialOffsetSection
  abel

/-- The derivative of the restored equation at the centre is the actual spatial linearization. -/
theorem fderiv_spatialOffsetSection_zero {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : StripLp (E := E) 4) (hbackground : background ∈ boundedCompositionDomain U) :
    fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF e) 0 =
      T.spatialLinearization background U hU G F hG hF :=
  (T.spatialOffsetSection_hasFDerivAt_zero background U hU G F hG hF e hbackground).fderiv

/-- **Sub-ball quadratic estimate.** If the value reader is bounded by `C`, the source ball of
radius `ρ` lies in the coordinate region, `C ρ < r`, and the principal coefficient and the Hadamard
factor of the zeroth coefficient are `K`-Lipschitz along the background on the fibre ball of radius
`r` at every point of the open strip, then the remainder of the section relative to the actual
linearization satisfies the quadratic difference estimate with constant `2 K C` on the source
ball. -/
theorem norm_spatialRemainder_sub_le_of_subBall {E H M Z : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) {ρ r C K : ℝ}
    (hReg : closedBall (0 : StripW1p δ planes 4) ρ ⊆ T.region) (hK : 0 ≤ K)
    (hValue : ‖T.fullBoundedValue‖ ≤ C) (hρ : C * ρ < r)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (x y : StripW1p δ planes 4) (hx : x ∈ closedBall (0 : StripW1p δ planes 4) ρ)
    (hy : y ∈ closedBall (0 : StripW1p δ planes 4) ρ) :
    ‖remainder (T.spatialSection background U hU G F hG hF)
          (T.spatialLinearization background U hU G F hG hF) x -
        remainder (T.spatialSection background U hU G F hG hF)
          (T.spatialLinearization background U hU G F hG hF) y‖ ≤
      2 * K * C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let S := T.spatialSection background U hU G F hG hF
  let D := T.spatialLinearization background U hU G F hG hF
  show ‖remainder S D x - remainder S D y‖ ≤ 2 * K * C * (‖x‖ + ‖y‖) * ‖x - y‖
  have hC : 0 ≤ C := T.fullBoundedValue.opNorm_nonneg.trans hValue
  let a :=S x - S y - D (x - y)
  have hA : remainder S D x - remainder S D y = a := by
    unfold remainder a
    rw [map_sub]
    abel
  rw [hA]
  have hV (q : StripW1p δ planes 4) (z : ℝ × ℝ) : ‖T.fullBoundedValue q z‖ ≤ C * ‖q‖ :=
    ((T.fullBoundedValue q).norm_coe_le_norm z).trans ((T.fullBoundedValue.le_opNorm q).trans
      (mul_le_mul_of_nonneg_right hValue (norm_nonneg q)))
  have hVD (z : ℝ × ℝ) : ‖T.fullBoundedValue x z - T.fullBoundedValue y z‖ ≤ C * ‖x - y‖ := by
    have h := hV (x - y) z
    rwa [map_sub, sub_apply] at h
  have hSmall (q : StripW1p δ planes 4) (hq : q ∈ closedBall (0 : StripW1p δ planes 4) ρ)
      (z : ℝ × ℝ) : T.fullBoundedValue q z ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]
    exact (hV q z).trans_lt ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hq) hC).trans_lt
      hρ)
  have hAE : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure (ℝ × ℝ)), ‖a z‖ ≤
      (2 * K * C * ‖x‖) * ‖(x - y).val z‖ + (2 * K * C * ‖x - y‖) * ‖y.val z‖ + 0 * ‖y.val z‖ := by
    filter_upwards [Lp.coeFn_sub (S x - S y) (D (x - y)), Lp.coeFn_sub (S x) (S y),
      SpatialStripTube.spatialSection_factored_ae T background U hU G F hG hF hbackground x (hReg hx),
      SpatialStripTube.spatialSection_factored_ae T background U hU G F hG hF hbackground y (hReg hy),
      SpatialStripTube.spatialLinearization_factored_ae T background U hU G F hG hF hbackground
        (x - y),
      Lp.coeFn_sub x.val y.val,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z ha hxy hX hY hD hJ hz
    let g (u : E) := G (background z, u)
    let f (u : E) := fiberHadamardFactor F (background z, u)
    let u := T.fullBoundedValue x z
    let v := T.fullBoundedValue y z
    have hu : u ∈ ball (0 : E) r := hSmall x hx z
    have hv : v ∈ ball (0 : E) r := hSmall y hy z
    have h0 : (0 : E) ∈ ball (0 : E) r :=
      mem_ball_self ((norm_nonneg u).trans_lt (mem_ball_zero_iff.mp hu))
    let j := (x - y).val z
    let q := y.val z
    have hj : j = x.val z - q := by
      change (x.val - y.val) z = _
      rw [hJ, Pi.sub_apply]
    have hRead : a z = (g u - g 0) j.2.2 + (f u - f 0) j.1 +
        ((g u - g v) q.2.2 + (f u - f v) q.1) := by
      change ((S x - S y) - D (x - y)) z = _
      rw [ha, Pi.sub_apply, hxy, Pi.sub_apply, hX, hY, hD]
      change _ - _ - (j.2.1 + g 0 j.2.2 + f 0 j.1) = _
      rw [hj]
      simp only [sub_apply, map_sub, Prod.fst_sub, Prod.snd_sub]
      abel
    have htr (l : E →L[ℝ] E) (h : ‖l‖ ≤ K * C * ‖x‖) (q₀ : E) (hq : ‖q₀‖ ≤ ‖j‖) :
        ‖l q₀‖ ≤ (K * C * ‖x‖) * ‖j‖ :=
      (l.le_opNorm q₀).trans (mul_le_mul h hq (norm_nonneg _) (by positivity))
    have htr' (l : E →L[ℝ] E) (h : ‖l‖ ≤ K * C * ‖x - y‖) (q₀ : E) (hq : ‖q₀‖ ≤ ‖q‖) :
        ‖l q₀‖ ≤ (K * C * ‖x - y‖) * ‖q‖ :=
      (l.le_opNorm q₀).trans (mul_le_mul h hq (norm_nonneg _) (by positivity))
    have hB₀ := hLipschitz z hz u hu 0 h0
    have hB₁ := hLipschitz z hz u hu v hv
    have hK₀ : K * ‖u - 0‖ ≤ K * C * ‖x‖ := by
      rw [sub_zero, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hV x z) hK
    have hK₁ : K * ‖u - v‖ ≤ K * C * ‖x - y‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hVD z) hK
    rw [hRead]
    apply (norm_add_le _ _).trans
    have h₀ := (norm_add_le _ _).trans (add_le_add
      (htr _ (hB₀.1.trans hK₀) j.2.2 ((norm_snd_le j.2).trans (norm_snd_le j)))
      (htr _ (hB₀.2.trans hK₀) j.1 (norm_fst_le j)))
    have h₁ := (norm_add_le _ _).trans (add_le_add
      (htr' _ (hB₁.1.trans hK₁) q.2.2 ((norm_snd_le q.2).trans (norm_snd_le q)))
      (htr' _ (hB₁.2.trans hK₁) q.1 (norm_fst_le q)))
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  have h := norm_le_three_of_ae_norm_le (f := a) (g := (x - y).val) (h := y.val) (k := y.val)
    (a := 2 * K * C * ‖x‖) (b := 2 * K * C * ‖x - y‖) (c := 0) (by positivity) (by positivity)
    le_rfl hAE
  change ‖a‖ ≤ 2 * K * C * ‖x‖ * ‖x - y‖ + 2 * K * C * ‖x - y‖ * ‖y‖ + 0 * ‖y‖ at h
  exact h.trans_eq (by ring)

/-- **Sub-ball estimate for the restored equation.** Under the hypotheses of
`norm_spatialRemainder_sub_le_of_subBall`, with `C ρ < r ≤ T.radius`, the source ball lies in the
coordinate region and the restored equation (any offset) satisfies the quadratic difference estimate
relative to its own derivative at the centre, with constant `2 K C`. -/
theorem spatialOffsetSection_quadratic_of_subBall {E H M Z : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) (e : StripLp (E := E) 4)
    {ρ r C K : ℝ} (hK : 0 ≤ K) (hValue : ‖T.fullBoundedValue‖ ≤ C) (hρ : C * ρ < r)
    (hr : r ≤ T.radius)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖) :
    closedBall (0 : StripW1p δ planes 4) ρ ⊆ T.region ∧
      ∀ x ∈ closedBall (0 : StripW1p δ planes 4) ρ, ∀ y ∈ closedBall (0 : StripW1p δ planes 4) ρ,
        ‖remainder (T.spatialOffsetSection background U hU G F hG hF e)
              (fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF e) 0) x -
            remainder (T.spatialOffsetSection background U hU G F hG hF e)
              (fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF e) 0) y‖ ≤
          2 * K * C * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hReg : closedBall (0 : StripW1p δ planes 4) ρ ⊆ T.region :=
    closedBall_subset_region_of_value_norm T hValue (hρ.trans_le hr)
  refine ⟨hReg, fun x hx y hy ↦ ?_⟩
  rw [fderiv_spatialOffsetSection_zero T background U hU G F hG hF e hbackground,
    remainder_spatialOffsetSection, remainder_spatialOffsetSection]
  exact norm_spatialRemainder_sub_le_of_subBall T background U hU G F hG hF hbackground hReg hK
    hValue hρ hLipschitz x y hx hy

end JainFirst.Unconditional.StageGluing.Nonlinear.Estimate
