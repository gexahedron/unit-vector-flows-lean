module

public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Core
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# Value absorption in the original continuation completion

For a zero in the range of the supplied right inverse, the useful defect is
`Q (F 0)`.  Its norm tends to zero whenever the same retained correction tends
to zero: `Q (F 0) = -x - Q (N x)`.  Thus the value-smallness argument does not
need a new residual estimate or a bound on the centre derivative.

The tube-level calculation below is the generic value estimate of
`CollarValueUniqueness.StageSupport.norm_spatialRemainder_le_value_of_subBall`,
reproduced here with its actual analytic imports.  Importing that ordinary-stage
file would also import the unrelated ordinary coherent-correction construction.
The calculation retains the full offset and the original weighted jet norm.
No Sobolev-smallness hypothesis is imposed on the zero to be identified.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingValueUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Abstract

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A right inverse is a left inverse on its own range. -/
theorem inverse_apply_derivative_of_mem_range
    (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) {x : E} (hx : x ∈ Q.range) :
    Q (D x) = x := by
  obtain ⟨v, rfl⟩ := hx
  exact congrArg Q (DFunLike.congr_fun hDQ v)

/-- The projected centre residual is determined by the same supplied zero. -/
theorem inverse_centre_eq_of_known_zero
    (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    {x : E} (hx : x ∈ Q.range) (hx0 : f x = 0) :
    Q (f 0) = -x - Q (remainder f D x) := by
  have hproj := inverse_apply_derivative_of_mem_range D Q hDQ hx
  simp only [remainder, hx0, zero_sub, map_sub, map_neg, hproj]
  abel

/-- The norm of the projected centre residual uses no norm bound on `D`. -/
theorem norm_inverse_centre_le_of_known_zero
    (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    {A : ℝ} (hQ : ‖Q‖ ≤ A) {x : E} (hx : x ∈ Q.range) (hx0 : f x = 0) :
    ‖Q (f 0)‖ ≤ ‖x‖ + A * ‖remainder f D x‖ := by
  rw [inverse_centre_eq_of_known_zero f D Q hDQ hx hx0]
  exact (norm_sub_le _ _).trans (by
    rw [norm_neg]
    exact add_le_add_left (Q.le_of_opNorm_le hQ _) _)

/-- A quadratic remainder turns the smallness of the supplied zero into
smallness of the projected centre residual. -/
theorem norm_inverse_centre_le_of_quadratic
    (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    {A C ρ : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A) (hρ : 0 ≤ ρ)
    (hquadratic : ∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ,
      ‖remainder f D u - remainder f D v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x : E} (hxBall : x ∈ closedBall (0 : E) ρ)
    (hx : x ∈ Q.range) (hx0 : f x = 0) :
    ‖Q (f 0)‖ ≤ ‖x‖ + A * C * ‖x‖ ^ 2 := by
  have hrem := JainFirst.StripGluing.norm_remainder_le hρ hquadratic hxBall
  calc
    ‖Q (f 0)‖ ≤ ‖x‖ + A * ‖remainder f D x‖ :=
      norm_inverse_centre_le_of_known_zero f D Q hDQ hQ hx hx0
    _ ≤ ‖x‖ + A * (C * ‖x‖ ^ 2) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hrem hA) _
    _ = ‖x‖ + A * C * ‖x‖ ^ 2 := by ring

/-- Value-form absorption with the projected defect.  The zero itself
need only lie in the range of `Q`, not in a small source-norm ball. -/
theorem norm_le_two_inverse_centre_of_value_remainder
    (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    {A κ ν : ℝ} (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A)
    {y : E} (hy : y ∈ Q.range) (hy0 : f y = 0)
    (hrem : ‖remainder f D y‖ ≤ κ * ν * ‖y‖)
    (hsmall : 2 * A * κ * ν ≤ 1) :
    ‖y‖ ≤ 2 * ‖Q (f 0)‖ := by
  have hcentre := inverse_centre_eq_of_known_zero f D Q hDQ hy hy0
  have hyEq : y = -Q (f 0) - Q (remainder f D y) := by
    rw [hcentre]
    abel
  have hnorm : ‖y‖ ≤ ‖Q (f 0)‖ + A * (κ * ν * ‖y‖) := by
    calc
      ‖y‖ = ‖-Q (f 0) - Q (remainder f D y)‖ := congrArg norm hyEq
      _ ≤ ‖Q (f 0)‖ + ‖Q (remainder f D y)‖ := by
        simpa only [norm_neg] using norm_sub_le (-Q (f 0)) (Q (remainder f D y))
      _ ≤ ‖Q (f 0)‖ + A * ‖remainder f D y‖ :=
        add_le_add_left (Q.le_of_opNorm_le hQ _) _
      _ ≤ ‖Q (f 0)‖ + A * (κ * ν * ‖y‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hrem hA) _
  have hsmallNorm := mul_le_mul_of_nonneg_right hsmall (norm_nonneg y)
  nlinarith

/-- Two sufficiently small zeros in the same range coincide.  This is
proved from the quadratic difference bound, with no supplied uniqueness
predicate and no replacement of either zero. -/
theorem eq_of_zeros_mem_range_of_quadratic
    (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    {A C ρ r : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ A)
    (hrρ : r ≤ ρ) (hsmall : 2 * A * C * r < 1)
    (hquadratic : ∀ u ∈ closedBall (0 : E) ρ, ∀ v ∈ closedBall (0 : E) ρ,
      ‖remainder f D u - remainder f D v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖)
    {x y : E} (hxNorm : ‖x‖ ≤ r) (hyNorm : ‖y‖ ≤ r)
    (hx : x ∈ Q.range) (hy : y ∈ Q.range) (hx0 : f x = 0) (hy0 : f y = 0) :
    x = y := by
  have hxBall : x ∈ closedBall (0 : E) ρ := mem_closedBall_zero_iff.mpr (hxNorm.trans hrρ)
  have hyBall : y ∈ closedBall (0 : E) ρ := mem_closedBall_zero_iff.mpr (hyNorm.trans hrρ)
  have hxProj := inverse_apply_derivative_of_mem_range D Q hDQ hx
  have hyProj := inverse_apply_derivative_of_mem_range D Q hDQ hy
  have hdiff : x - y = -Q (remainder f D x - remainder f D y) := by
    simp only [remainder, hx0, hy0, zero_sub, map_sub, map_neg, hxProj, hyProj]
    abel
  have hnorm : ‖x - y‖ ≤ (2 * A * C * r) * ‖x - y‖ := by
    calc
      ‖x - y‖ = ‖Q (remainder f D x - remainder f D y)‖ := by rw [hdiff, norm_neg]
      _ ≤ A * ‖remainder f D x - remainder f D y‖ := Q.le_of_opNorm_le hQ _
      _ ≤ A * (C * (‖x‖ + ‖y‖) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hquadratic x hxBall y hyBall) hA
      _ ≤ A * (C * (r + r) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hxNorm hyNorm) hC) (norm_nonneg _)) hA
      _ = (2 * A * C * r) * ‖x - y‖ := by ring
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : (2 * A * C * r) * ‖x - y‖ < ‖x - y‖ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hpos
  exact (not_lt_of_ge hnorm) hlt

end Abstract

section Tube

variable {X H M Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X}

/-- The first-order remainder is bounded by the coordinate sup norm times
the original weighted jet norm.  Fibre bounds are needed only on the
smaller ball reached by the given values, at points of the open strip. -/
theorem norm_spatial_remainder_le_value
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × X → X →L[ℝ] X) (F : Z × X → X)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) {r L : ℝ} (hL : 0 ≤ L)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : X) r, ∀ v ∈ ball (0 : X) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ L * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        L * ‖u - v‖)
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) (hxr : ‖T.fullBoundedValue x‖ < r) :
    ‖remainder (T.spatialSection background U hU G F hG hF)
        (T.spatialLinearization background U hU G F hG hF) x‖ ≤
      2 * L * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  set S := T.spatialSection background U hU G F hG hF
  set D := T.spatialLinearization background U hU G F hG hF
  have hS0 : S 0 = 0 := T.spatialSection_zero background U hU G F hG hF
  have h0 : (0 : X) ∈ ball (0 : X) r :=
    mem_ball_self ((norm_nonneg (T.fullBoundedValue x)).trans_lt hxr)
  have hAE : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure (ℝ × ℝ)), ‖remainder S D x z‖ ≤
      (2 * L * ‖T.fullBoundedValue x‖) *
        ‖(x : Lp (X × X × X) 4 (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))) z‖ := by
    have hrem : remainder S D x = S x - D x := by
      unfold remainder
      rw [hS0, sub_zero]
    rw [hrem]
    filter_upwards [Lp.coeFn_sub (S x) (D x),
      SpatialStripTube.spatialSection_factored_ae T background U hU G F hG hF hbackground x hx,
      SpatialStripTube.spatialLinearization_factored_ae T background U hU G F hG hF hbackground x,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hsub hX hD hz
    rw [hsub, Pi.sub_apply, hX, hD]
    set u := T.fullBoundedValue x z
    set j := x.val z
    have huV : ‖u‖ ≤ ‖T.fullBoundedValue x‖ := (T.fullBoundedValue x).norm_coe_le_norm z
    have hu : u ∈ ball (0 : X) r := mem_ball_zero_iff.mpr (huV.trans_lt hxr)
    obtain ⟨hG₀, hB₀⟩ := hLipschitz z hz u hu 0 h0
    rw [sub_zero] at hG₀ hB₀
    have hsplit : j.2.1 + G (background z, u) j.2.2 + fiberHadamardFactor F (background z, u) j.1 -
        (j.2.1 + G (background z, 0) j.2.2 + fiberHadamardFactor F (background z, 0) j.1) =
        (G (background z, u) - G (background z, 0)) j.2.2 +
          (fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, 0)) j.1 := by
      simp only [sub_apply]
      abel
    rw [hsplit]
    have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
    have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
    have hLu : L * ‖u‖ ≤ L * ‖T.fullBoundedValue x‖ := mul_le_mul_of_nonneg_left huV hL
    have t₁ : ‖(G (background z, u) - G (background z, 0)) j.2.2‖ ≤
        (L * ‖T.fullBoundedValue x‖) * ‖j‖ :=
      ((G (background z, u) - G (background z, 0)).le_opNorm _).trans
        (mul_le_mul (hG₀.trans hLu) hj₂ (norm_nonneg _) (by positivity))
    have t₂ : ‖(fiberHadamardFactor F (background z, u) -
        fiberHadamardFactor F (background z, 0)) j.1‖ ≤ (L * ‖T.fullBoundedValue x‖) * ‖j‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hB₀.trans hLu) hj₁ (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add t₁ t₂).trans_eq ?_)
    ring
  have h := Lp.norm_le_mul_norm_of_ae_le_mul hAE
  calc
    ‖remainder S D x‖ ≤ 2 * L * ‖T.fullBoundedValue x‖ *
        ‖(x : Lp (X × X × X) 4 (volume.restrict Floer.openStrip : Measure (ℝ × ℝ)))‖ := h
    _ = 2 * L * ‖T.fullBoundedValue x‖ * ‖x‖ := rfl

/-- The same estimate for the actual restored section, keeping its full
offset and taking its actual derivative at the centre. -/
theorem norm_spatial_offset_remainder_le_value
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × X → X →L[ℝ] X) (F : Z × X → X)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) (offset : StripLp (E := X) 4)
    {r L : ℝ} (hL : 0 ≤ L)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : X) r, ∀ v ∈ ball (0 : X) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ L * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        L * ‖u - v‖)
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) (hxr : ‖T.fullBoundedValue x‖ < r) :
    ‖remainder (T.spatialOffsetSection background U hU G F hG hF offset)
        (fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF offset) 0) x‖ ≤
      2 * L * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  rw [StageGluing.Nonlinear.Estimate.fderiv_spatialOffsetSection_zero
      T background U hU G F hG hF offset hbackground,
    StageGluing.Nonlinear.Estimate.remainder_spatialOffsetSection]
  exact norm_spatial_remainder_le_value T background U hU G F hG hF hbackground hL hLipschitz x hx hxr

end Tube

section Framed

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- Value-form remainder at an arbitrary original framed section. -/
theorem framed_section_remainder_le_value
    {A : FixedCoefficients incl F} {centre : C(ChordInterval × ChordInterval, M)}
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {r L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ q ∈ A.backgroundSet, ∀ x ∈ ball (0 : X) r, ∀ y ∈ ball (0 : X) r,
      ‖A.principal (q, x) - A.principal (q, y)‖ ≤ L * ‖x - y‖ ∧
      ‖fiberHadamardFactor A.zeroth (q, x) - fiberHadamardFactor A.zeroth (q, y)‖ ≤
        L * ‖x - y‖)
    (x : StripW1p δ S.planes 4) (hx : x ∈ S.tube.region)
    (hxr : ‖S.tube.fullBoundedValue x‖ < r) :
    ‖remainder S.sectionMap (fderiv ℝ S.sectionMap 0) x‖ ≤
      2 * L * ‖S.tube.fullBoundedValue x‖ * ‖x‖ := by
  have hEq : S.sectionMap = S.tube.spatialOffsetSection S.background A.domain A.domain_open
      A.principal A.zeroth
      (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le)))
      (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball S.tube_radius.le)))
      S.offset := by
    funext y
    exact (S.section_eq y).trans (add_comm _ _)
  rw [hEq]
  exact norm_spatial_offset_remainder_le_value S.tube S.background A.domain A.domain_open
    A.principal A.zeroth _ _ S.background_mem_domain S.offset hL
    (fun z _ u hu v hv ↦ hLip _ (S.background_mem z) u hu v hv) x hx hxr

/-- One positive value tolerance for every framed section with the fixed
coefficient data and the supplied inverse bound.  In particular the
tolerance is chosen before the neck length and does not change the tube,
its original positive weight, or its full coordinate region. -/
theorem exists_fixed_value_absorption
    (A : FixedCoefficients incl F) {inverseBound : ℝ} (hA : 0 < inverseBound) :
    ∃ ν > (0 : ℝ), ∀ (centre : C(ChordInterval × ChordInterval, M))
      (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (Q : StripLp (E := X) 4 →L[ℝ] StripW1p δ S.planes 4),
      (fderiv ℝ S.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ (StripLp (E := X) 4) →
      ‖Q‖ ≤ inverseBound →
      ∀ y : StripW1p δ S.planes 4, y ∈ S.tube.region → y ∈ Q.range → S.sectionMap y = 0 →
        ‖S.tube.fullBoundedValue y‖ ≤ ν → ‖y‖ ≤ 2 * ‖Q (S.sectionMap 0)‖ := by
  have : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨L, hL, hLip⟩ := JainFirst.Floer.V4.exists_spatialSplice_fibre_lipschitz_of_compact
    A.principal A.zeroth A.backgroundSet_compact A.domain_open A.backgroundSet_subset
    A.radius_pos A.principal_smooth A.zeroth_smooth
  have hr := A.radius_pos
  let ν : ℝ := min (A.radius / 4) (1 / (4 * inverseBound * L + 1))
  have hden : 0 < 4 * inverseBound * L + 1 := by positivity
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  have hνr : ν < A.radius / 2 :=
    (min_le_left _ _).trans_lt (by linarith [A.radius_pos])
  have hsmall : 2 * inverseBound * (2 * L) * ν ≤ 1 := by
    have hnum : 0 ≤ 4 * inverseBound * L := by positivity
    have hνle : ν ≤ 1 / (4 * inverseBound * L + 1) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hνle hnum
    have hquot : 4 * inverseBound * L * (1 / (4 * inverseBound * L + 1)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one hden).mpr (by linarith)
    nlinarith [hmul.trans hquot]
  refine ⟨ν, hν, ?_⟩
  intro centre S Q hDQ hQ y hy hyQ hy0 hyv
  have hrem : ‖remainder S.sectionMap (fderiv ℝ S.sectionMap 0) y‖ ≤
      (2 * L) * ν * ‖y‖ := by
    have h := framed_section_remainder_le_value S hL
      (fun q hq u hu v hv ↦ hLip q hq u v hu hv) y hy (hyv.trans_lt hνr)
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyv (by positivity)) (norm_nonneg _))
  exact norm_le_two_inverse_centre_of_value_remainder S.sectionMap
    (fderiv ℝ S.sectionMap 0) Q hDQ hA.le hQ hyQ hy0 hrem hsmall

end Framed

end JainFirst.Unconditional.ContinuationBreakingValueUniqueness
