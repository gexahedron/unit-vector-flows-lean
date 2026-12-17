module

public import JainFirst.Unconditional.StageCoherentCorrections.PairNewton
public import JainFirst.Unconditional.StageGluing.Nonlinear.Main
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall
public import JainFirst.Unconditional.Polygon.Close.SliceValueClose
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# Value-form absorption for one restored preglue (support for `Stage.lean`)

Lane `collar_value_uniqueness`, agent O. Three layers, all on the literal objects:

* **Tube layer.** `norm_spatialRemainder_le_value_of_subBall`: the value form of the remainder bound of the native
  spatial strip section (`Polygon.Close.norm_spatialRemainder_le_value`) with the fibre Lipschitz bounds required
  only at points of the open strip and on a fibre ball `ball 0 r` that contains the values of the state
  (`‖T.fullBoundedValue x‖ < r`), which is the form proved for the retained frames
  (`Nonlinear.framedFibreLipschitz`). The offset version `norm_spatialOffsetRemainder_le_value_of_subBall` is relative
  to the actual derivative of the restored equation at the centre.
* **Chart layer.** For a restored preglue `B` (`OrdinaryStagePreglueEquation.lean`), `chartState B` is the
  projection-only transport from the source of the native chart `B.nativeChart` to the source of the coefficient tube
  `B.coefficientSection.tube` (the planes are equal: `chartPlanes_eq`); the region, the section map, the centre
  derivative are those of the tube (`mem_region_chartState`, `sectionMap_eq`, `fderiv_sectionMap_zero`). The native
  chart has no value reader of its own; the value reader is `B.coefficientSection.tube.fullBoundedValue ∘ chartState B`.
  For a retained frame family `chartState` is literally the published `literalCoefficientState`
  (`chartState_retained`).
* **Absorption.** `norm_le_of_zero_of_value`: a zero `y` of the literal restored equation `B.nativeChart.sectionMap`
  in the region and in the range of a right inverse `Q` (`‖Q‖ ≤ A`) of its centre derivative, whose values are bounded
  by `ν < r` with `4 A K ν ≤ 1` (`K` a fibre Lipschitz constant on `ball 0 r`), satisfies `‖y‖ ≤ 2 A ‖F(0)‖`
  (`Polygon.Close.norm_le_of_zero_mem_range`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.Stage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.StripGluing (remainder)
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  (stripPlanesCongr stripPlanesCongr_val literalPlanes literalCoefficientState)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- `1 ≤ 4` for the `L⁴` carriers (named, so that it cannot clash with another module of this namespace). -/
local instance stageSupportFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Tube layer -/

section Tube

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- **Value form of the remainder bound, sub-ball version.** At a state `x` of the tube region whose values lie in
the fibre ball of radius `r` (`‖T.fullBoundedValue x‖ < r`), if the principal coefficient and the Hadamard factor of
the zeroth coefficient are `K`-Lipschitz along the background on `ball 0 r` at every point of the open strip, then the
first-order remainder at `0` of the native spatial section is at most `2 K ‖values of x‖ ‖x‖`. -/
theorem norm_spatialRemainder_le_value_of_subBall
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) {r K : ℝ} (hK : 0 ≤ K)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) (hxr : ‖T.fullBoundedValue x‖ < r) :
    ‖remainder (T.spatialSection background U hU G F hG hF)
        (T.spatialLinearization background U hU G F hG hF) x‖ ≤
      2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  set S := T.spatialSection background U hU G F hG hF
  set D := T.spatialLinearization background U hU G F hG hF
  have hS0 : S 0 = 0 := T.spatialSection_zero background U hU G F hG hF
  have h0 : (0 : E) ∈ ball (0 : E) r :=
    mem_ball_self ((norm_nonneg (T.fullBoundedValue x)).trans_lt hxr)
  have hAE : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure (ℝ × ℝ)), ‖remainder S D x z‖ ≤
      (2 * K * ‖T.fullBoundedValue x‖) * ‖(x : Lp (E × E × E) 4
        (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))) z‖ := by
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
    have hu : u ∈ ball (0 : E) r := mem_ball_zero_iff.2 (huV.trans_lt hxr)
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
  calc ‖remainder S D x‖ ≤ 2 * K * ‖T.fullBoundedValue x‖ *
        ‖(x : Lp (E × E × E) 4 (volume.restrict Floer.openStrip : Measure (ℝ × ℝ)))‖ := h
    _ = 2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := rfl

/-- **Value form of the remainder bound of the restored equation**, relative to its own derivative at the centre
(any offset `e`; the offset cancels). -/
theorem norm_spatialOffsetRemainder_le_value_of_subBall
    (T : SpatialStripTube I (M := M) δ planes)
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) (e : StripLp (E := E) 4) {r K : ℝ} (hK : 0 ≤ K)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖G (background z, u) - G (background z, v)‖ ≤ K * ‖u - v‖ ∧
      ‖fiberHadamardFactor F (background z, u) - fiberHadamardFactor F (background z, v)‖ ≤
        K * ‖u - v‖)
    (x : StripW1p δ planes 4) (hx : x ∈ T.region) (hxr : ‖T.fullBoundedValue x‖ < r) :
    ‖remainder (T.spatialOffsetSection background U hU G F hG hF e)
        (fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF e) 0) x‖ ≤
      2 * K * ‖T.fullBoundedValue x‖ * ‖x‖ := by
  rw [StageGluing.Nonlinear.Estimate.fderiv_spatialOffsetSection_zero T background U hU G F hG hF e hbackground,
    StageGluing.Nonlinear.Estimate.remainder_spatialOffsetSection]
  exact norm_spatialRemainder_le_value_of_subBall T background U hU G F hG hF hbackground hK hLipschitz x hx hxr

end Tube

/-! ## Chart layer: the native chart of a restored preglue and its coefficient tube -/

section Chart

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Y" => StripLp (E := Fibre) 4

/-- The trace planes of the coefficient tube of a restored preglue `B`. -/
abbrev tubePlanes (B : RestoredPreglue G φ P u v R δ) : Bool → ℝ → Submodule ℝ Fibre :=
  mixedStageCompatibleCoreSpatialPlanes G φ B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport

/-- The native chart of `B` has exactly the trace planes of its coefficient tube. -/
theorem chartPlanes_eq (B : RestoredPreglue G φ P u v R δ) : B.nativeChart.planes = tubePlanes B := by
  simp only [RestoredPreglue.nativeChart, CoefficientSection.chart]

/-- The projection-only transport from the source of the native chart to the source of the coefficient tube. -/
def chartState (B : RestoredPreglue G φ P u v R δ) :
    StripW1p δ B.nativeChart.planes 4 ≃L[ℝ] StripW1p δ (tubePlanes B) 4 :=
  stripPlanesCongr (chartPlanes_eq B)

theorem chartState_val (B : RestoredPreglue G φ P u v R δ) (y : StripW1p δ B.nativeChart.planes 4) :
    (chartState B y).val = y.val :=
  stripPlanesCongr_val _ _

theorem norm_chartState (B : RestoredPreglue G φ P u v R δ) (y : StripW1p δ B.nativeChart.planes 4) :
    ‖chartState B y‖ = ‖y‖ := by
  change ‖(chartState B y).val‖ = ‖y.val‖
  rw [chartState_val]

/-- The region of the native chart is that of the coefficient tube. -/
theorem mem_region_chartState (B : RestoredPreglue G φ P u v R δ) (y : StripW1p δ B.nativeChart.planes 4) :
    chartState B y ∈ B.coefficientSection.tube.region ↔ y ∈ B.nativeChart.region := by
  simp only [chartState, stripPlanesCongr, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

/-- The section map of the native chart is the literal restored equation of the coefficient section. -/
theorem sectionMap_eq_equation (B : RestoredPreglue G φ P u v R δ) (y : StripW1p δ B.nativeChart.planes 4) :
    B.nativeChart.sectionMap y = B.coefficientSection.equation B.offset (chartState B y) := by
  simp only [chartState, stripPlanesCongr, RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

/-- The restored equation of the coefficient section is the tube's restored spatial (offset) section. -/
theorem equation_eq_spatialOffsetSection (B : RestoredPreglue G φ P u v R δ) (e : Y) :
    B.coefficientSection.equation e =
      B.coefficientSection.tube.spatialOffsetSection B.coefficientSection.background
        B.coefficientSection.domain B.coefficientSection.domain_open _ _
        B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth e := by
  simp only [CoefficientSection.equation]

/-- The centre value of the native chart is the restored offset (the weighted geometric residual). -/
theorem sectionMap_zero (B : RestoredPreglue G φ P u v R δ) : B.nativeChart.sectionMap 0 = B.offset := by
  rw [sectionMap_eq_equation, map_zero, CoefficientSection.equation_zero]

/-- **Absorption at one restored preglue.** Let `Q` be a right inverse of the centre derivative of the literal
restored equation of `B`, with `‖Q‖ ≤ A`, and let the two actual coefficient maps be `L`-Lipschitz along the retained
background on the fibre ball of radius `r` at every point of the open strip. Every zero `y` of the restored equation
in the coordinate region and in the range of `Q`, whose continuous values (read by the coefficient tube) are bounded
by `ν < r` with `4 A L ν ≤ 1`, satisfies `‖y‖ ≤ 2 A ‖F(0)‖`. -/
theorem norm_le_of_zero_of_value (B : RestoredPreglue G φ P u v R δ) {r L A ν : ℝ} (hL : 0 ≤ L)
    (hLipschitz : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) r, ∀ y ∈ ball (0 : Fibre) r,
      ‖mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure (B.coefficientSection.background z, x) -
        mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure (B.coefficientSection.background z, y)‖ ≤ L * ‖x - y‖ ∧
      ‖fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
          B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure) (B.coefficientSection.background z, x) -
        fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ
          B.auxiliaryAxes (FullPhysicalPreglue.core G (B.construction.physical G φ P))
          (P.data s).complexStructure) (B.coefficientSection.background z, y)‖ ≤ L * ‖x - y‖)
    (Q : Y →L[ℝ] StripW1p δ B.nativeChart.planes 4)
    (hDQ : (fderiv ℝ B.nativeChart.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ Y)
    (hA : 0 ≤ A) (hQ : ‖Q‖ ≤ A) (y : StripW1p δ B.nativeChart.planes 4)
    (hy : y ∈ B.nativeChart.region) (hyQ : y ∈ Q.range) (hy0 : B.nativeChart.sectionMap y = 0)
    (hyν : ‖B.coefficientSection.tube.fullBoundedValue (chartState B y)‖ ≤ ν) (hνr : ν < r)
    (hsmall : 4 * A * L * ν ≤ 1) :
    ‖y‖ ≤ 2 * A * ‖B.nativeChart.sectionMap 0‖ := by
  have hcs : chartState B y = y := Subtype.ext (chartState_val B y)
  have hyν' : ‖B.coefficientSection.tube.fullBoundedValue y‖ ≤ ν := by
    rw [← hcs]
    exact hyν
  have hrem := norm_spatialOffsetRemainder_le_value_of_subBall B.coefficientSection.tube
    B.coefficientSection.background B.coefficientSection.domain B.coefficientSection.domain_open _ _
    B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth
    B.coefficientSection.background_mem B.offset hL hLipschitz y hy (hyν'.trans_lt hνr)
  have h2L : 0 ≤ 2 * L := by positivity
  have hrem' : ‖remainder B.nativeChart.sectionMap (fderiv ℝ B.nativeChart.sectionMap 0) y‖ ≤
      (2 * L) * ν * ‖y‖ :=
    calc ‖remainder B.nativeChart.sectionMap (fderiv ℝ B.nativeChart.sectionMap 0) y‖
        ≤ 2 * L * ‖B.coefficientSection.tube.fullBoundedValue y‖ * ‖y‖ := hrem
      _ ≤ (2 * L) * ν * ‖y‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyν' h2L) (norm_nonneg _)
  have hsm : 2 * A * (2 * L) * ν ≤ 1 := by
    have h : 2 * A * (2 * L) * ν = 4 * A * L * ν := by ring
    rw [h]
    exact hsmall
  exact Polygon.Close.norm_le_of_zero_mem_range B.nativeChart.sectionMap
    (fderiv ℝ B.nativeChart.sectionMap 0) Q hDQ hA hQ hyQ hy0 hrem' hsm

/-- **From the chart form to the tube form.** A value-uniqueness statement for the literal restored equation in the
source of the native chart (with the family's own right inverse `Q` and solution `sol`) is the same statement in the
source of the coefficient tube: there the equation is the coefficient section's restored equation
`B.coefficientSection.equation B.offset`, the region and the value reader are the tube's own, and the inverse and the
solution are carried by the projection-only transport `chartState B`. -/
theorem tube_of_chart (B : RestoredPreglue G φ P u v R δ) (Q : Y →L[ℝ] StripW1p δ B.nativeChart.planes 4)
    (sol : StripW1p δ B.nativeChart.planes 4) {A ν : ℝ}
    (h : ∀ y : StripW1p δ B.nativeChart.planes 4, y ∈ B.nativeChart.region → y ∈ Q.range →
      B.nativeChart.sectionMap y = 0 →
      ‖B.coefficientSection.tube.fullBoundedValue (chartState B y)‖ ≤ ν →
      ‖y‖ ≤ 2 * A * ‖B.nativeChart.sectionMap 0‖ ∧ y = sol) :
    ∀ y ∈ B.coefficientSection.tube.region, y ∈ ((chartState B).toContinuousLinearMap.comp Q).range →
      B.coefficientSection.equation B.offset y = 0 →
      ‖B.coefficientSection.tube.fullBoundedValue y‖ ≤ ν →
      ‖y‖ ≤ 2 * A * ‖B.offset‖ ∧ y = chartState B sol := by
  intro y hy hyQ hy0 hyν
  obtain ⟨x, rfl⟩ : ∃ x, chartState B x = y := ⟨(chartState B).symm y, (chartState B).apply_symm_apply y⟩
  have hx : x ∈ B.nativeChart.region := (mem_region_chartState B x).1 hy
  have hxQ : x ∈ Q.range := by
    obtain ⟨η, hη⟩ := LinearMap.mem_range.1 hyQ
    refine LinearMap.mem_range.2 ⟨η, (chartState B).injective ?_⟩
    simpa using hη
  have hx0 : B.nativeChart.sectionMap x = 0 := by
    rw [sectionMap_eq_equation]
    exact hy0
  obtain ⟨hn, he⟩ := h x hx hxQ hx0 hyν
  refine ⟨?_, by rw [he]⟩
  rw [norm_chartState, ← sectionMap_zero]
  exact hn

/-- For a retained frame family `W`, the transport `chartState` is literally the published projection-only transport
`literalCoefficientState` of the twisted source construction. -/
theorem chartState_retained {hw : StageWeight G φ P δ} (W : RetainedFrames G φ hw u v) (R : ℝ)
    (hR : W.frames.start ≤ R) :
    chartState (W.restored R hR) = literalCoefficientState W ⟨R, hR⟩ := rfl

end Chart

end JainFirst.Unconditional.CollarValueUniqueness.Stage
