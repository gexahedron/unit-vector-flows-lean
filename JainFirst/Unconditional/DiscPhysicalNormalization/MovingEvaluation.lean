module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import TauCeti.Analysis.Sobolev.Morrey.Basic
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Moving physical samples on the original weighted completion

Moving evaluations are norm-continuous on the actual weighted W1,4 source.
This uses the local square-root Morrey estimate for its genuine first jet,
followed by density in that same source.  It does not assert norm continuity
of moving evaluation on all continuous functions.  The original source
gauges then give the result on each retained measured face family.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace DiscScaleFrames
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (stripJet_eq_smul_pointJet)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Pos" => Ioi (0 : ℝ)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem derivative_le_pointJet (ξ : Point → E) (z : Point) :
    ‖fderiv ℝ ξ z‖ ≤ 2 * ‖TauCeti.StripSobolev.jet ξ z‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    ‖fderiv ℝ ξ z w‖ =
        ‖w.1 • fderiv ℝ ξ z (1, 0) + w.2 • fderiv ℝ ξ z (0, 1)‖ := by
      conv_lhs => rw [hw, map_add, map_smul, map_smul]
    _ ≤ |w.1| * ‖fderiv ℝ ξ z (1, 0)‖ + |w.2| * ‖fderiv ℝ ξ z (0, 1)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        (w.1 • fderiv ℝ ξ z (1, 0)) (w.2 • fderiv ℝ ξ z (0, 1))
    _ ≤ ‖w‖ * ‖TauCeti.StripSobolev.jet ξ z‖ +
        ‖w‖ * ‖TauCeti.StripSobolev.jet ξ z‖ := by
      gcongr
      · exact norm_fst_le w
      · exact TauCeti.StripSobolev.norm_fderiv_one_zero_le_norm_jet ξ z
      · exact norm_snd_le w
      · exact TauCeti.StripSobolev.norm_fderiv_zero_one_le_norm_jet ξ z
    _ = (2 * ‖TauCeti.StripSobolev.jet ξ z‖) * ‖w‖ := by ring

private theorem smooth_weighted_derivative_eLpNorm_le
    {δ : ℝ} (hδ : 0 ≤ δ) {ξ : Point → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (v : Lp (E × E × E) 4 μ)
    (hv : (v : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) :
    eLpNorm (fderiv ℝ ξ) 4 μ ≤ ENNReal.ofReal 2 * ‖v‖ₑ := by
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hξo : ContDiffOn ℝ 1 ξ Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hm : AEStronglyMeasurable (fderiv ℝ ξ) μ :=
    (hξo.continuousOn_fderiv_of_isOpen hOpen le_rfl).aestronglyMeasurable hOpen.measurableSet
  have hBound : ∀ᵐ z ∂μ, ‖fderiv ℝ ξ z‖ ≤ 2 * ‖v z‖ := by
    filter_upwards [hv, ae_restrict_mem hOpen.measurableSet] with z hraw hz
    apply (derivative_le_pointJet ξ z).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [hraw, stripJet_eq_smul_pointJet δ ξ hz, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hδ (abs_nonneg _)))
  simpa only [Lp.eNorm_def] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hBound (4 : ℝ≥0∞)

private theorem exists_smooth_weighted_local_morrey :
    ∃ C ≥ (0 : ℝ), ∀ (δ : ℝ), 0 ≤ δ → ∀ (ξ : Point → E),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → ∀ (v : Lp (E × E × E) 4 μ),
      (v : Point → E × E × E) =ᵐ[μ] stripJet δ ξ →
      ∀ p q : Point,
        ball (midpoint ℝ p q) ‖p - q‖ ⊆ Floer.openStrip →
        ‖ξ p - ξ q‖ ≤ C * Real.sqrt (dist p q) * ‖v‖ := by
  let ω : ℝ := (volume : Measure Point).real (ball 0 1)
  let K : ℝ := (2 : ℝ) ^ (2 + 1) / (2 * ω) *
    (2 * ω * (4 - 1) / (4 - 2)) ^ (1 - 1 / 4 : ℝ)
  have hω : 0 ≤ ω := measureReal_nonneg
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  let C : ℝ := 2 * K * Real.sqrt 2
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hK) (Real.sqrt_nonneg _)
  refine ⟨C, hC, fun δ hδ ξ hξ v hv p q hBall ↦ ?_⟩
  have hξBall : ContDiffOn ℝ 1 ξ (ball (midpoint ℝ p q) ‖p - q‖) :=
    (hξ.of_le (by simp)).mono (hBall.trans (fun _ hz ↦ Ioo_subset_Icc_self hz))
  have hMorrey := enorm_sub_le_of_contDiffOn_ball_midpoint_of_finrank_lt
    (μ := (volume : Measure Point)) (p := (4 : ℝ≥0)) hξBall (by norm_num)
  have hMorrey' : ‖ξ p - ξ q‖ₑ ≤
      ENNReal.ofReal (K * (2 * ‖p - q‖) ^ (1 / 2 : ℝ)) *
        eLpNorm (fderiv ℝ ξ) 4 (volume.restrict (ball (midpoint ℝ p q) ‖p - q‖)) := by
    convert hMorrey using 1 <;> norm_num [K, ω]
  have hD : eLpNorm (fderiv ℝ ξ) 4
      (volume.restrict (ball (midpoint ℝ p q) ‖p - q‖)) ≤ ENNReal.ofReal 2 * ‖v‖ₑ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hBall le_rfl)).trans
      (smooth_weighted_derivative_eLpNorm_le hδ hξ v hv)
  have hM := hMorrey'.trans (mul_le_mul_right hD _)
  have hFactor : 0 ≤ K * (2 * ‖p - q‖) ^ (1 / 2 : ℝ) :=
    mul_nonneg hK (Real.rpow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _)
  have hReal : ‖ξ p - ξ q‖ ≤
      (K * (2 * ‖p - q‖) ^ (1 / 2 : ℝ)) * (2 * ‖v‖) := by
    have h := ENNReal.toReal_mono (by finiteness) hM
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hFactor,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hReal
  refine hReal.trans_eq ?_
  rw [_root_.dist_eq_norm_sub]
  dsimp only [C]
  ring

section Native

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (T : SpatialStripTube I (M := M) δ planes)

/-- Evaluation of the unchanged actual tube value reader. -/
def nativeEvaluation (p : Point) : StripW1p δ planes 4 →L[ℝ] E :=
  (BoundedContinuousFunction.evalCLM ℝ p).comp T.fullBoundedValue

/-- The local Morrey estimate is uniform over the original completed
source unit ball. It is not inferred from continuity of each state. -/
theorem exists_nativeEvaluation_local_modulus (hδ : 0 ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∀ (p q : Point), p ∈ Floer.openStrip → q ∈ Floer.openStrip →
      ball (midpoint ℝ p q) ‖p - q‖ ⊆ Floer.openStrip →
      ‖nativeEvaluation T p - nativeEvaluation T q‖ ≤ C * Real.sqrt (dist p q) := by
  obtain ⟨C, hC, hSmooth⟩ := exists_smooth_weighted_local_morrey (E := E)
  refine ⟨C, hC, fun p q hp hq hBall ↦ ?_⟩
  let L : StripW1p δ planes 4 →L[ℝ] E := nativeEvaluation T p - nativeEvaluation T q
  let good : Set (StripW1p δ planes 4) :=
    {b | ‖L b‖ ≤ (C * Real.sqrt (dist p q)) * ‖b‖}
  have hgood : IsClosed good :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  have hCore : range (representedInclusion (E := E) δ planes) ⊆ good := by
    rintro _ ⟨b, rfl⟩
    change ‖T.fullBoundedValue b.val.2 p - T.fullBoundedValue b.val.2 q‖ ≤ _
    rw [T.fullBoundedValue_smooth b.val.1 b.val.2 b.property.1 b.property.2
      (Ioo_subset_Icc_self hp),
      T.fullBoundedValue_smooth b.val.1 b.val.2 b.property.1 b.property.2
        (Ioo_subset_Icc_self hq)]
    exact hSmooth δ hδ b.val.1 b.property.1 b.val.2.val b.property.2 p q hBall
  exact L.opNorm_le_bound (mul_nonneg hC (Real.sqrt_nonneg _)) fun b ↦
    closure_minimal hCore hgood (denseRange_representedInclusion δ planes b)

private theorem midpoint_ball_subset_ball {p q : Point} {r : ℝ}
    (hp : p ∈ ball q (r / 2)) :
    ball (midpoint ℝ p q) ‖p - q‖ ⊆ ball q r := by
  intro z hz
  have hpq : dist p q < r / 2 := hp
  have hzm : dist z (midpoint ℝ p q) < dist p q := by
    simpa only [mem_ball, _root_.dist_eq_norm_sub] using hz
  have hmq : dist (midpoint ℝ p q) q ≤ dist p q := by
    rw [dist_midpoint_right]
    norm_num
    linarith [show 0 ≤ dist p q from dist_nonneg]
  exact mem_ball.2 (by linarith [dist_triangle z (midpoint ℝ p q) q])

/-- The physical point may move in the open strip in operator norm on
the original weighted W1,4 completion. -/
theorem continuous_nativeEvaluation (hδ : 0 ≤ δ) :
    Continuous (fun p : Floer.openStrip ↦ nativeEvaluation T p.val) := by
  obtain ⟨C, hC, hMod⟩ := exists_nativeEvaluation_local_modulus T hδ
  apply continuous_iff_continuousAt.2
  intro q
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.preimage continuous_snd : IsOpen Floer.openStrip) q.val q.property
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hp : ∀ᶠ p : Floer.openStrip in 𝓝 q, p.val ∈ ball q.val (r / 2) :=
    continuous_subtype_val.continuousAt.eventually
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
  have hBound : ∀ᶠ p : Floer.openStrip in 𝓝 q,
      ‖nativeEvaluation T p.val - nativeEvaluation T q.val‖ ≤
        C * Real.sqrt (dist p.val q.val) := by
    filter_upwards [hp] with p hp
    exact hMod p.val q.val p.property q.property
      ((midpoint_ball_subset_ball hp).trans hBall)
  have hDist : Tendsto (fun p : Floer.openStrip ↦ dist p.val q.val) (𝓝 q) (𝓝 0) := by
    simpa only [dist_self] using
      (continuous_subtype_val.continuousAt.dist continuousAt_const).tendsto
  have hLimit : Tendsto (fun p : Floer.openStrip ↦ C * Real.sqrt (dist p.val q.val))
      (𝓝 q) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hDist)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hBound hLimit

end Native

section Measured

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Square, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

/-- The physical sample in the exact original measured coordinates. -/
def measuredEvaluation (p : Point) :
    FaceConformalW1p side node ε δ Q.native.chart.planes →L[ℝ] E :=
  (nativeEvaluation Q.native.tube p).comp Q.sourceEquiv.symm.toContinuousLinearMap

theorem measuredEvaluation_apply (p : Point)
    (b : FaceConformalW1p side node ε δ Q.native.chart.planes) :
    measuredEvaluation Q p b = Q.readValue b p := rfl

theorem continuous_measuredEvaluation (hδ : 0 ≤ δ) :
    Continuous (fun p : Floer.openStrip ↦ measuredEvaluation Q p.val) :=
  (continuous_nativeEvaluation Q.native.tube hδ).clm_comp continuous_const

end Measured

section Family

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : Pos → C(Square, M)}
  {δ : ℝ} {side : Bool} {node : ℝ}
  (Q : ∀ a : Pos, ConformalRetainedDiscSection A x lower upper
    (centre a) δ side node a.val)
  (a₀ : Pos) (D : DiscScaleFrameFamily Q a₀)

/-- At a moving physical point the source map still acts by precisely
the already retained physical frame. -/
theorem transported_measuredEvaluation_eq (a : D.gauge.neighborhood)
    (p : Point) (hp : p ∈ Floer.closedStrip) :
    (measuredEvaluation (Q a.val) p).comp (D.source a).toContinuousLinearMap =
      (D.gauge.forwardField a p).comp (measuredEvaluation (Q a₀) p) := by
  ext v
  change (Q a.val).readValue (D.source a v) p =
    D.gauge.forwardField a p ((Q a₀).readValue v p)
  rw [D.gauge.forward_apply]
  exact sourceTransport_readValue (Q a₀) (Q a.val) (D.gauge.gauge a)
    D.weight_nonneg v hp

/-- Actual moving disc-window samples are norm-continuous after the
original local source identifications at every positive base scale. -/
theorem continuous_moving_measuredEvaluation
    (point : D.gauge.neighborhood → Floer.openStrip) (hPoint : Continuous point) :
    Continuous (fun a : D.gauge.neighborhood ↦
      (measuredEvaluation (Q a.val) (point a).val).comp
        (D.source a).toContinuousLinearMap) := by
  have hp : Continuous (fun a : D.gauge.neighborhood ↦ (point a).val) :=
    continuous_subtype_val.comp hPoint
  have hField : Continuous (fun a : D.gauge.neighborhood ↦
      D.gauge.forwardField a (point a).val) :=
    continuous_eval.comp (D.gauge.continuous_forward.prodMk hp)
  have hEval : Continuous (fun a : D.gauge.neighborhood ↦
      measuredEvaluation (Q a₀) (point a).val) :=
    (continuous_measuredEvaluation (Q a₀) D.weight_nonneg).comp hPoint
  exact (hField.clm_comp hEval).congr fun a ↦
    (transported_measuredEvaluation_eq Q a₀ D a (point a).val
      (Ioo_subset_Icc_self (point a).property)).symm

end Family

end JainFirst.Unconditional.DiscPhysicalNormalization
