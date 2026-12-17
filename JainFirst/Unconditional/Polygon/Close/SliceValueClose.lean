module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNewtonCorrection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# CLOSE-strip, uniform form: small-valued slice zeros are the Newton zero

The upgrade "`C⁰`-close solutions are `W^{1,4}_δ`-close" is a consequence of the
**quasilinear** structure of the native Cauchy–Riemann section: the section is linear in the
weighted jet with coefficients depending only on the continuous values, so its first-order
remainder at `0` is bounded by the *sup norm of the values* times the Sobolev norm
(`norm_spatialRemainder_le_value`). Together with a bounded right inverse `Q` of the
linearization this gives, with constants depending only on `‖Q‖` and the Lipschitz constant of
the coefficients (hence uniform along a gluing family):

* `norm_le_of_zero_of_apriori`, `norm_le_of_zero_mem_range` (abstract): a zero `y` with
  `‖remainder f D y‖ ≤ κ ν ‖y‖` and `2 A κ ν ≤ 1` satisfies `‖y‖ ≤ 2 (A ‖f 0‖ + Γ)` under an a
  priori estimate `‖y‖ ≤ A ‖D y‖ + Γ`, and `‖y‖ ≤ 2 A ‖f 0‖` in the slice `range Q`.
* `eq_of_zero_mem_range_of_remainder_value` (abstract): such a slice zero is the unique Newton
  zero of the slice ball (for `exists_unique_zero_in_slice`,
  `exists_continuous_sliceZero_of_splice` and every other slice-uniqueness statement).
* `norm_spatialRemainder_le_value`: the remainder estimate for the native spatial strip
  section, on the weighted completion `StripW1p δ planes 4`.
* `exists_spatialOffsetSection_zero_unique_of_value_le`: the native Newton zero of
  `exists_spatialOffsetSection_zero_in_nativeSlice` is the only zero of the restored equation in
  the tube region and in the slice whose continuous values have sup norm at most
  `1 / (4 A K)`. No ball condition in the Sobolev norm, no uniform exponential decay and no
  elliptic estimate is needed: smallness of the values suffices.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Close

open JainFirst.StripGluing JainFirst.Analysis JainFirst.NativeInterface.V2

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Absorption.** A zero `y` of `f` whose first-order remainder at `0` is bounded by
`κ ν ‖y‖` (`ν` the size of its values), under an a priori estimate
`‖y‖ ≤ A ‖D y‖ + Γ` and `2 A κ ν ≤ 1`, satisfies `‖y‖ ≤ 2 (A ‖f 0‖ + Γ)`. -/
theorem norm_le_of_zero_of_apriori (f : E → F) (D : E →L[ℝ] F) {A Γ κ ν : ℝ} (hA : 0 ≤ A)
    {y : E} (hest : ‖y‖ ≤ A * ‖D y‖ + Γ) (hzero : f y = 0)
    (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) :
    ‖y‖ ≤ 2 * (A * ‖f 0‖ + Γ) := by
  have hDy : D y = -(f 0) - remainder f D y := by
    unfold remainder
    rw [hzero]
    abel
  have hnorm : ‖D y‖ ≤ ‖f 0‖ + κ * ν * ‖y‖ := by
    rw [hDy]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add le_rfl hrem)
  have h1 : ‖y‖ ≤ A * ‖f 0‖ + A * (κ * ν * ‖y‖) + Γ := by
    have := mul_le_mul_of_nonneg_left hnorm hA
    linarith
  have h2 : A * (κ * ν * ‖y‖) ≤ ‖y‖ / 2 := by
    have hy := norm_nonneg y
    nlinarith
  linarith

/-- **Absorption in the slice.** A zero in the range of a right inverse `Q` with `‖Q‖ ≤ A`
satisfies `‖y‖ ≤ 2 A ‖f 0‖` as soon as its remainder is `≤ κ ν ‖y‖` with `2 A κ ν ≤ 1`. -/
theorem norm_le_of_zero_mem_range (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) {A κ ν : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A)
    {y : E} (hy : y ∈ Q.range) (hzero : f y = 0)
    (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) :
    ‖y‖ ≤ 2 * A * ‖f 0‖ := by
  obtain ⟨η, rfl⟩ := LinearMap.mem_range.1 hy
  have hη : D (Q η) = η := by
    have := congrArg (fun L : F →L[ℝ] F ↦ L η) hDQ
    simpa using this
  have hest : ‖Q η‖ ≤ A * ‖D (Q η)‖ + 0 := by
    rw [hη, add_zero]
    exact Q.le_of_opNorm_le hQ η
  have h := norm_le_of_zero_of_apriori f D hA hest hzero hrem hsmall
  have h' : ‖Q η‖ ≤ 2 * A * ‖f 0‖ := by linarith
  exact h'

/-- **Small-valued slice zeros are the Newton zero.** If `x` is the unique zero of `f` in the
slice `range Q` and the ball of radius `r`, with `2 A ‖f 0‖ ≤ r`, then every zero `y` in the
slice with `‖remainder f D y‖ ≤ κ ν ‖y‖` and `2 A κ ν ≤ 1` equals `x`. -/
theorem eq_of_zero_mem_range_of_remainder_value (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) {A κ ν r : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A)
    (hdefect : 2 * A * ‖f 0‖ ≤ r) {x : E}
    (huniq : ∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → f y = 0 → y = x)
    {y : E} (hy : y ∈ Q.range) (hzero : f y = 0)
    (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖) (hsmall : 2 * A * κ * ν ≤ 1) : y = x := by
  refine huniq y ?_ hy hzero
  rw [mem_closedBall_zero_iff]
  exact (norm_le_of_zero_mem_range f D Q hDQ hA hQ hy hzero hrem hsmall).trans hdefect

end Abstract

section Spatial

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Source" => StripW1p δ planes 4
local notation "Target" => StripLp (E := E) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- **Quasilinear remainder bound.** At a state `x` of the tube region, the first-order
remainder at `0` of the native spatial strip section is bounded by twice the fibre Lipschitz
constant times the sup norm of the actual continuous values of `x` times its weighted norm. -/
theorem norm_spatialRemainder_le_value
    (hbackground : background ∈ boundedCompositionDomain U) {K : ℝ} (hK : 0 ≤ K)
    (hLipschitz : ∀ z : Point, ∀ u : E, u ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, 0)‖ ≤ K * ‖u‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, 0)‖ ≤
        K * ‖u‖)
    (x : Source) (hx : x ∈ T.region) :
    ‖remainder (T.spatialSection background U hU G F hG hF)
        (T.spatialLinearization background U hU G F hG hF) x‖ ≤
      2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  set S := T.spatialSection background U hU G F hG hF
  set D := T.spatialLinearization background U hU G F hG hF
  have hS0 : S 0 = 0 := T.spatialSection_zero background U hU G F hG hF
  have hAE : ∀ᵐ z ∂ν, ‖remainder S D x z‖ ≤
      (2 * K * ‖T.fullBoundedValue x‖) * ‖(x : Lp (E × E × E) 4 ν) z‖ := by
    have hrem : remainder S D x = S x - D x := by
      unfold remainder
      rw [hS0, sub_zero]
    rw [hrem]
    filter_upwards [Lp.coeFn_sub (S x) (D x),
      T.spatialSection_factored_ae background U hU G F hG hF hbackground x hx,
      T.spatialLinearization_factored_ae background U hU G F hG hF hbackground x]
      with z hsub hX hD
    rw [hsub, Pi.sub_apply, hX, hD]
    set u := T.fullBoundedValue x z
    set j := x.val z
    have hu : u ∈ ball (0 : E) T.radius := by
      rw [show u = T.fullBoundedValue x z from rfl, T.fullBoundedValue_apply]
      exact T.value_ball hx _
    have huV : ‖u‖ ≤ ‖T.fullBoundedValue x‖ := (T.fullBoundedValue x).norm_coe_le_norm z
    obtain ⟨hG₀, hB₀⟩ := hLipschitz z u hu
    have hsplit : j.2.1 + G (background z, u) j.2.2 + fiberHadamardFactor F (background z, u) j.1 -
        (j.2.1 + G (background z, 0) j.2.2 + fiberHadamardFactor F (background z, 0) j.1) =
        (G (background z, u) - G (background z, 0)) j.2.2 +
          (fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, 0)) j.1 := by
      simp only [sub_apply]
      abel
    rw [hsplit]
    have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
    have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
    have hKu : K * ‖u‖ ≤ K * ‖T.fullBoundedValue x‖ := mul_le_mul_of_nonneg_left huV hK
    have t₁ : ‖(G (background z, u) - G (background z, 0)) j.2.2‖ ≤
        (K * ‖T.fullBoundedValue x‖) * ‖j‖ :=
      ((G (background z, u) - G (background z, 0)).le_opNorm _).trans
        (mul_le_mul (hG₀.trans hKu) hj₂ (norm_nonneg _) (by positivity))
    have t₂ : ‖(fiberHadamardFactor F (background z, u) -
        fiberHadamardFactor F (background z, 0)) j.1‖ ≤ (K * ‖T.fullBoundedValue x‖) * ‖j‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hB₀.trans hKu) hj₁ (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add t₁ t₂).trans_eq ?_)
    ring
  have h := Lp.norm_le_mul_norm_of_ae_le_mul hAE
  calc ‖remainder S D x‖ ≤ 2 * K * ‖T.fullBoundedValue x‖ * ‖(x : Lp (E × E × E) 4 ν)‖ := h
    _ = 2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := rfl

/-- **CLOSE-strip for the native Newton correction (uniform form).** Under the hypotheses of
`exists_spatialOffsetSection_zero_in_nativeSlice` (bounded right inverse `Q`, `‖Q‖ ≤ A`, fibre
Lipschitz constant `K`, small defect), the native Newton zero `b` of the restored equation is
the only zero `y` in the tube region and in the slice `range Q` whose continuous values satisfy
`4 A K ‖values y‖ ≤ 1`; such a zero has `‖y‖ ≤ 2 A ‖e‖`. All constants are those of the Newton
statement, so the conclusion is uniform along any family (e.g. gluing parameters) with uniform
`A`, `C`, `K`, `r` and defect. -/
theorem exists_spatialOffsetSection_zero_unique_of_value_le
    (e : Target) (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • F (background z, 0))
    (hδ : 0 ≤ δ) (hbackground : background ∈ boundedCompositionDomain U)
    (Q : Target →L[ℝ] Source)
    (hQ : (T.spatialLinearization background U hU G F hG hF).comp Q =
      ContinuousLinearMap.id ℝ Target)
    {r A C K : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hBound : ‖Q‖ ≤ A) (hValue : ‖T.fullBoundedValue‖ ≤ C)
    (hRegion : closedBall (0 : Source) r ⊆ T.region)
    (hLipschitz : ∀ z : Point, ∀ u v : E, u ∈ ball (0 : E) T.radius → v ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (hSmall : 4 * A * (2 * K * C) * r ≤ 1) (hDefect : A * ‖e‖ ≤ r / 2) :
    ∃ b ∈ closedBall (0 : Source) r, b ∈ Q.range ∧
      T.spatialOffsetSection background U hU G F hG hF e b = 0 ∧ ‖b‖ ≤ 2 * A * ‖e‖ ∧
      ∀ y ∈ T.region, y ∈ Q.range → T.spatialOffsetSection background U hU G F hG hF e y = 0 →
        4 * A * K * ‖T.fullBoundedValue y‖ ≤ 1 → ‖y‖ ≤ 2 * A * ‖e‖ ∧ y = b := by
  obtain ⟨b, hb, hbQ, hbz, hbn, huniq, -⟩ := T.exists_spatialOffsetSection_zero_in_nativeSlice
    background U hU G F hG hF e he hδ hbackground Q hQ hr hA hC hK hBound hValue hRegion
    hLipschitz hSmall hDefect
  refine ⟨b, hb, hbQ, hbz, hbn, fun y hy hyQ hyz hyv ↦ ?_⟩
  set S := T.spatialOffsetSection background U hU G F hG hF e
  set D := T.spatialLinearization background U hU G F hG hF
  have hS0 : S 0 = e := T.spatialOffsetSection_zero background U hU G F hG hF e
  have hRem : remainder S D y = remainder (T.spatialSection background U hU G F hG hF) D y := by
    unfold remainder S SpatialStripTube.spatialOffsetSection
    abel
  have hLip0 : ∀ z : Point, ∀ u : E, u ∈ ball (0 : E) T.radius →
      ‖G (background z, u) - G (background z, 0)‖ ≤ K * ‖u‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, 0)‖ ≤
        K * ‖u‖ := by
    intro z u hu
    simpa only [sub_zero] using hLipschitz z u 0 hu (mem_ball_self T.radius_pos)
  have hrem : ‖remainder S D y‖ ≤ (2 * K) * ‖T.fullBoundedValue y‖ * ‖y‖ := by
    rw [hRem]
    exact norm_spatialRemainder_le_value T background U hU G F hG hF hbackground hK hLip0 y hy
  have hsm : 2 * A * (2 * K) * ‖T.fullBoundedValue y‖ ≤ 1 := by linarith
  have hnorm := norm_le_of_zero_mem_range S D Q hQ hA hBound hyQ hyz hrem hsm
  rw [hS0] at hnorm
  refine ⟨hnorm, huniq y ?_ hyQ hyz⟩
  rw [mem_closedBall_zero_iff]
  linarith

end Spatial

end JainFirst.Unconditional.Polygon.Close
