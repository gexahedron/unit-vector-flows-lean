module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.Readout

/-!
# Vanishing integrated longitudinal error of the original corrections

The uniform readout estimate and the unchanged positive weight give a
vanishing integral of the squared longitudinal velocity error. No bound on
the energy of a corrected map, no different completed norm and no
neck-dependent comparison constant is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

/-- Squared ambient longitudinal difference of two original physical maps. -/
def velocityErrorSq (q p : C(Square, M)) (z : Point) : ℝ :=
  ‖fderiv ℝ (incl ∘ stripMap q) z ds -
    fderiv ℝ (incl ∘ stripMap p) z ds‖ ^ 2

omit [ProperSpace X] [FiniteDimensional ℝ X] [IsManifold I ∞ M] in
/-- Smoothness of the two literal maps makes their longitudinal error
measurable on the original open strip. -/
theorem velocityErrorSq_aestronglyMeasurable
    (q p : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip)
    (hp : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap p) Floer.closedStrip) :
    AEStronglyMeasurable (velocityErrorSq (incl := incl) q p) ν := by
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hqs : ContDiffOn ℝ ∞ (incl ∘ stripMap q) Floer.openStrip :=
    ((incl.contMDiff.comp_contMDiffOn hq).contDiffOn).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hps : ContDiffOn ℝ ∞ (incl ∘ stripMap p) Floer.openStrip :=
    ((incl.contMDiff.comp_contMDiffOn hp).contDiffOn).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hqD := (hqs.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply
    (continuousOn_const (c := ds))
  have hpD := (hps.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply
    (continuousOn_const (c := ds))
  exact ((hqD.sub hpD).norm.pow 2).aestronglyMeasurable (μ := volume) ho.measurableSet

/-- The integrated square of the velocity error is bounded by the square
of the same original unweighted jet, with one constant fixed before every
retained centre, frame and correction. -/
theorem exists_integrated_velocity_error_bound (A : FixedCoefficients incl F)
    (hδ : 0 < δ) :
    ∃ C ≥ (0 : ℝ), ∀ {centre : C(Square, M)}
      (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.tube.map b)) Floer.closedStrip →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap centre) Floer.closedStrip →
      Integrable (velocityErrorSq (incl := incl) (S.tube.map b) centre) ν ∧
        (∫ z, velocityErrorSq (incl := incl) (S.tube.map b) centre z ∂ν) ≤
          C * ∫ z, ‖Real.exp (-δ * |z.1|) • b.val z‖ ^ 2 ∂ν := by
  obtain ⟨L, hL, hError⟩ := exists_framed_velocity_error_bound
    (K := K) (lower := lower) (upper := upper) (lowerBrane := lowerBrane)
    (upperBrane := upperBrane) (input := input) (output := output) A hδ.le
  refine ⟨L ^ 2, sq_nonneg _, ?_⟩
  intro centre S b hb hSmooth hCentre
  have hm := velocityErrorSq_aestronglyMeasurable (incl := incl)
    (S.tube.map b) centre hSmooth hCentre
  have hraw := integrable_sq_unweightedStripJet hδ S.planes b
  have hpoint : ∀ᵐ z ∂ν, velocityErrorSq (incl := incl) (S.tube.map b) centre z ≤
      L ^ 2 * ‖Real.exp (-δ * |z.1|) • b.val z‖ ^ 2 := by
    filter_upwards [hError S b hb hSmooth] with z hz
    change ‖_‖ ^ 2 ≤ _
    calc
      _ ≤ (L * ‖Real.exp (-δ * |z.1|) • b.val z‖) ^ 2 := by gcongr
      _ = _ := mul_pow _ _ 2
  have hint : Integrable (velocityErrorSq (incl := incl) (S.tube.map b) centre) ν := by
    apply (hraw.const_mul (L ^ 2)).mono' hm
    filter_upwards [hpoint] with z hz
    have hnonneg : (0 : ℝ) ≤ velocityErrorSq (incl := incl) (S.tube.map b) centre z := by
      unfold velocityErrorSq
      exact sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hz
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ z, L ^ 2 * ‖Real.exp (-δ * |z.1|) • b.val z‖ ^ 2 ∂ν :=
      integral_mono_ae hint (hraw.const_mul (L ^ 2)) hpoint
    _ = _ := integral_const_mul _ _

/-- Along the same sequence of original frames and states, vanishing
weighted correction norms force the integrated velocity error to vanish. -/
theorem tendsto_integrated_velocity_error_zero (A : FixedCoefficients incl F)
    (hδ : 0 < δ) (centre : ℕ → C(Square, M))
    (S : ∀ n, FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output A (centre n))
    (b : ∀ n, StripW1p δ (S n).planes 4)
    (hb : ∀ n, b n ∈ (S n).tube.region)
    (hSmooth : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap ((S n).tube.map (b n))) Floer.closedStrip)
    (hCentre : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (centre n)) Floer.closedStrip)
    (hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,
      velocityErrorSq (incl := incl) ((S n).tube.map (b n)) (centre n) z ∂ν)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_integrated_velocity_error_bound
    (K := K) (lower := lower) (upper := upper) (lowerBrane := lowerBrane)
    (upperBrane := upperBrane) (input := input) (output := output) A hδ
  have hlim := (tendsto_unweightedStripJet_sq_zero hδ
    (fun n ↦ (S n).planes) b hSmall).const_mul C
  simp only [mul_zero] at hlim
  apply squeeze_zero (fun n ↦ integral_nonneg (fun z ↦ sq_nonneg _))
    (fun n ↦ (hC (S n) (b n) (hb n) (hSmooth n) (hCentre n)).2) hlim

end JainFirst.Unconditional.ContinuationEnergyConvergence
