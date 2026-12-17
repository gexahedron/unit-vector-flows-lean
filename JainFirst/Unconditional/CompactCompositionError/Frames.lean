module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The centre frame bound holds before choosing the datum as well as the centre. It controls families in which the datum changes with the neck length. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

theorem changing_datum_bound (A : FixedCoefficients incl F) :
    ∃ B > (0 : ℝ), ∀ (K : ContinuationData form) (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre),
      ∀ z ∈ closedStrip, ∀ v : X,
        ‖W.tube.frame 0 z v‖ ≤
          B * ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z) v)‖ := by
  let L : F → X →L[ℝ] Amb := fun f ↦
    (fderiv ℝ A.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ F X)
  have hL : Continuous L :=
    ((A.readout_smooth.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  obtain ⟨B,hB,h⟩ := exists_norm_bounds_of_compact_injective_family
    A.featureSet_compact L hL.continuousOn A.readout_injective
  refine ⟨B,hB,fun K centre W z hz v ↦ ?_⟩
  have hb := (h (stripMap W.features z)
    (W.features_mem (stripParameter z.1, chordParameter z.2)) (W.tube.frame 0 z v)).2
  unfold L at hb
  rwa [readout_vertical_centre_frame W hz v] at hb

theorem window_section_bound (hδ : 0 ≤ δ) (A : FixedCoefficients incl F) :
    ∃ B > (0 : ℝ), ∀ (K : ContinuationData form) (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (d : ℝ), 0 ≤ d →
      (∀ z ∈ openStrip, |z.1| ≤ 1 →
        ‖(show Amb from mfderiv I 𝓘(ℝ, Amb) incl (stripMap centre z)
          (continuationNativeResidual K centre z))‖ ≤ d) →
      (∀ z ∈ openStrip, 1 < |z.1| → continuationNativeResidual K centre z = 0) →
      ‖W.sectionMap 0‖ ≤ B * d := by
  obtain ⟨B,hB,h⟩ := changing_datum_bound (form := form) (δ := δ) (lower := lower)
    (upper := upper) (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := input) (output := output) A
  refine ⟨B * Real.exp δ * (2 : ℝ) ^ (1 / (4 : ℝ)), by positivity, ?_⟩
  intro K centre W d hd hb hs
  have hle := section_zero_norm_le (rate := 0) (R := 0) (c := 0) W hδ
    (mul_nonneg hB.le hd) (by simp) (by
      intro z hz
      obtain ⟨hw,ho⟩ := mem_residualWindow_iff.mp hz
      rw [sub_zero] at hw
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
      exact (h K centre W z (Ioo_subset_Icc_self ho) _).trans
        (mul_le_mul_of_nonneg_left (hb z ho hw) hB.le))
    (fun z hz hw ↦ hs z hz (by simpa using hw))
  simp only [mul_zero,neg_zero,Real.exp_zero,mul_one] at hle
  exact hle.trans_eq (by ring)

end JainFirst.Unconditional.CompactCompositionError
