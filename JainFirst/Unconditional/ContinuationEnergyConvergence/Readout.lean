module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2
public import JainFirst.Unconditional.ContinuationFiniteEnergy.FramedEnergy
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Uniform longitudinal error of the original physical readout

The feature set, radius and first derivative bound are fixed before the
neck length. Subtracting the centre differential makes the background
derivative multiply the actual displacement. Thus the original raw weighted
jet controls the longitudinal velocity error with one fixed constant.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.NativePairedCompletedZero JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

section Readout

variable {Z X A : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A fixed differential estimate controls the difference of the two
actual longitudinal velocities. The same constant works for every feature
map with the prescribed image and derivative bound. -/
theorem readout_velocity_error_le
    (readout : Z × X → A) (hReadout : ContDiff ℝ ∞ readout)
    (χ : Point → Z) (ξ : Point → X) {z : Point}
    (hχ : DifferentiableAt ℝ χ z) (hξ : DifferentiableAt ℝ ξ z)
    {L B : ℝ} (hL : 0 ≤ L) (_hB : 0 ≤ B)
    (hD : ‖fderiv ℝ readout (χ z, ξ z)‖ ≤ L)
    (hDiff : ‖fderiv ℝ readout (χ z, ξ z) -
      fderiv ℝ readout (χ z, 0)‖ ≤ L * ‖ξ z‖)
    (hBg : ‖fderiv ℝ χ z ds‖ ≤ B) :
    ‖fderiv ℝ (fun w ↦ readout (χ w, ξ w)) z ds -
      fderiv ℝ (fun w ↦ readout (χ w, 0)) z ds‖ ≤
        (L * B) * ‖ξ z‖ + L * ‖fderiv ℝ ξ z ds‖ := by
  rw [reference_subtracted_fderiv_apply readout (hReadout.of_le (by simp)) χ ξ hχ hξ]
  have heq :
      fderiv ℝ (fun w ↦ readout (χ w, 0)) z ds +
          (fderiv ℝ readout (χ z, ξ z) - fderiv ℝ readout (χ z, 0))
            (fderiv ℝ χ z ds, 0) +
          fderiv ℝ readout (χ z, ξ z) (0, fderiv ℝ ξ z ds) -
        fderiv ℝ (fun w ↦ readout (χ w, 0)) z ds =
      (fderiv ℝ readout (χ z, ξ z) - fderiv ℝ readout (χ z, 0))
          (fderiv ℝ χ z ds, 0) +
        fderiv ℝ readout (χ z, ξ z) (0, fderiv ℝ ξ z ds) := by abel
  rw [heq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ‖fderiv ℝ readout (χ z, ξ z) - fderiv ℝ readout (χ z, 0)‖ *
          ‖(fderiv ℝ χ z ds, (0 : X))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖ξ z‖) * B := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact mul_le_mul hDiff hBg (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
      _ = _ := by ring
  · calc
      _ ≤ ‖fderiv ℝ readout (χ z, ξ z)‖ * ‖((0 : Z), fderiv ℝ ξ z ds)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)

end Readout

section Frames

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

/-- The literal corrected and preglued maps have a uniformly controlled
ambient longitudinal velocity difference. This estimate uses the original
weight, radius, feature set and trace planes, and does not assume that the
preglue satisfies the equation. -/
theorem exists_framed_velocity_error_bound (A : FixedCoefficients incl F)
    (hδ : 0 ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∀ {centre : C(Square, M)}
      (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (b : StripW1p δ S.planes 4), b ∈ S.tube.region →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.tube.map b)) Floer.closedStrip →
      ∀ᵐ z ∂ν,
        ‖fderiv ℝ (incl ∘ stripMap (S.tube.map b)) z ds -
          fderiv ℝ (incl ∘ stripMap centre) z ds‖ ≤
            C * ‖Real.exp (-δ * |z.1|) • b.val z‖ := by
  letI : CompleteSpace F := CompleteSpace.fst_of_prod (β := Point →L[ℝ] F)
  obtain ⟨L, hL, hDifferential⟩ := exists_readout_differential_bounds
    A.readout A.readout_smooth A.featureSet_compact A.radius_pos.le
  let B := max 0 A.jetBound
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨L * (B + 1), mul_nonneg hL (by positivity), ?_⟩
  intro centre S b hb hSmooth
  have hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : X) S.tube.radius,
      A.readout (stripMap S.features z, x) = incl (S.tube.tube (z, x)) := by
    intro z hz x hx
    exact S.readout_tube z hz x (by simpa only [S.tube_radius] using hx)
  have hξ := S.tube.continuation_value_smooth_of_physicalSmooth
    incl S.features S.features_smooth A.readout A.readout_smooth hRead hb hSmooth
  let χ := stripMap S.features
  let ξ : Point → X := S.tube.fullBoundedValue b
  have hξi : ContDiffOn ℝ 1 ξ Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hχi : ContDiffOn ℝ 1 χ Floer.openStrip :=
    (S.features_smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hopen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  filter_upwards [S.tube.fullBoundedValue_ae b,
    S.tube.coordinateWeakDerivative_ae_fderiv hδ b hξi,
    ae_restrict_mem hopen.measurableSet] with z hval hder hz
  have hzC := Ioo_subset_Icc_self hz
  have hClosedN : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset (hopen.mem_nhds hz) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hχd := (hχi.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hz)
  have hξd := (hξi.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hz)
  have hBg : ‖fderiv ℝ χ z ds‖ ≤ B := by
    rw [← fderivWithin_of_mem_nhds (hClosedN)]
    have h := (fderivWithin ℝ χ Floer.closedStrip z).le_opNorm ds
    simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at h
    exact h.trans ((S.features_deriv_le hzC).trans (le_max_right _ _))
  have hx : ξ z ∈ closedBall (0 : X) A.radius := by
    rw [mem_closedBall_zero_iff]
    simpa only [ξ, S.tube.fullBoundedValue_apply, S.tube_radius] using
      (mem_ball_zero_iff.mp (S.tube.value_ball hb (closedStripValuePoint z))).le
  obtain ⟨hD, hDiff⟩ := hDifferential (χ z)
    (S.features_mem (stripParameter z.1, chordParameter z.2)) (ξ z) hx
  have herror := readout_velocity_error_le A.readout A.readout_smooth χ ξ
    hχd hξd hL hB hD hDiff hBg
  have hcur : (fun w ↦ A.readout (χ w, ξ w)) =ᶠ[𝓝 z]
      (incl ∘ stripMap (S.tube.map b)) := by
    filter_upwards [hClosedN] with w hw
    have hwVal : ξ w ∈ ball (0 : X) A.radius := by
      simpa only [ξ, S.tube.fullBoundedValue_apply, S.tube_radius] using
        S.tube.value_ball hb (closedStripValuePoint w)
    exact (S.readout_tube w hw _ hwVal).trans
      (congrArg incl (S.tube.stripMap_eq_tube_fullBoundedValue hb hw)).symm
  have hctr : (fun w ↦ A.readout (χ w, 0)) =ᶠ[𝓝 z]
      (incl ∘ stripMap centre) := by
    filter_upwards [hClosedN] with w hw
    rw [S.readout_tube w hw 0 (mem_ball_self A.radius_pos)]
    have hmap := S.tube.stripMap_eq_tube_fullBoundedValue S.tube.zero_mem_region hw
    rw [map_zero, zero_apply] at hmap
    rw [← hmap, S.centre_map]
    rfl
  rw [hcur.fderiv_eq, hctr.fderiv_eq] at herror
  have hv : ‖ξ z‖ ≤ ‖Real.exp (-δ * |z.1|) • b.val z‖ := by
    rw [show ξ z = Real.exp (-δ * |z.1|) • (b.val z).1 from hval]
    simpa only [Prod.smul_fst] using
      (norm_fst_le (Real.exp (-δ * |z.1|) • b.val z))
  have hds := (DFunLike.congr_fun hder ds).symm
  simp only [SpatialStripTube.coordinateWeakDerivative, smul_apply,
    JainFirst.StripGluing.Sobolev.jetDerivativeL_apply, one_smul, zero_smul, add_zero] at hds
  have hd : ‖fderiv ℝ ξ z ds‖ ≤ ‖Real.exp (-δ * |z.1|) • b.val z‖ := by
    rw [show fderiv ℝ ξ z ds = Real.exp (-δ * |z.1|) • (b.val z).2.1 from hds]
    simpa only [Prod.smul_snd, Prod.smul_fst] using
      (norm_fst_le (Real.exp (-δ * |z.1|) • b.val z).2).trans
        (norm_snd_le (Real.exp (-δ * |z.1|) • b.val z))
  apply herror.trans
  calc
    (L * B) * ‖ξ z‖ + L * ‖fderiv ℝ ξ z ds‖ ≤
        (L * B) * ‖Real.exp (-δ * |z.1|) • b.val z‖ +
          L * ‖Real.exp (-δ * |z.1|) • b.val z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hv (mul_nonneg hL hB))
        (mul_le_mul_of_nonneg_left hd hL)
    _ = _ := by ring

end Frames

end JainFirst.Unconditional.ContinuationEnergyConvergence
