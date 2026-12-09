module

public import JainFirst.Floer.RoundDiscRawLinearCoordinates
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A prescribed vertical value at an interior point of the *old* real
compact-disc source. This only uses a literal smooth generator, not the
old normalization inverse or a model trace space. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jetD" => surfaceJet compactDiscNorm Floer.closedDisc

/-- At every old interior point, the original completed real disc source
contains a smooth raw jet with a prescribed value and support contained
in the interior. All the old boundary planes are retained. -/
theorem exists_oldRealCompactDisc_interior_value_bump
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (planes : ℂ → Submodule ℝ E)
    {q : ℂ} (hq : q ∈ Floer.openDisc) (e : E) :
    ∃ (ξ : ℂ → E) (v : RealCompactDiscW1p (p := 4) planes),
      ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧
        tsupport ξ ⊆ Floer.openDisc ∧ ξ q = e ∧
        (v.val : ℂ → E × E × E) =ᵐ[μD] jetD ξ := by
  have hOpen : IsOpen (Floer.openDisc : Set ℂ) := isOpen_ball
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.1 hOpen q hq
  let β : ContDiffBump q := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ξ (z : ℂ) : E := β z • e
  have hξ : ContDiff ℝ ∞ ξ := β.contDiff.smul contDiff_const
  have hCompact : HasCompactSupport ξ := β.hasCompactSupport.smul_right
  have hSupportB : tsupport (β : ℂ → ℝ) ⊆ Floer.openDisc := by
    rw [β.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show β.rOut < r from half_lt_self hr)).trans hBall
  have hSupport : tsupport ξ ⊆ Floer.openDisc :=
    (tsupport_smul_subset_left (β : ℂ → ℝ) (fun _ : ℂ ↦ e)).trans hSupportB
  have hValue : ξ q = e := by
    change β q • e = e
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), one_smul]
  have hBoundary (z : ℂ) (hz : z ∈ Floer.discBoundary) : ξ z ∈ planes z := by
    have hz' : z ∉ Floer.openDisc := by
      intro hzo
      have hs : dist z (0 : ℂ) = 1 := Metric.mem_sphere.mp hz
      exact (ne_of_lt (Metric.mem_ball.mp hzo)) hs
    rw [image_eq_zero_of_notMem_tsupport (fun hzS ↦ hz' (hSupport hzS))]
    exact (planes z).zero_mem
  have hμ : μD = (volume : Measure ℂ).restrict Floer.openDisc := by
    simp [surfaceMeasure, compactDiscNorm]
  let : IsFiniteMeasure μD := by
    constructor
    rw [hμ, Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have hAE : ∀ᵐ z ∂μD, z ∈ Floer.openDisc := by
    rw [hμ]
    exact ae_restrict_mem hOpen.measurableSet
  let j (z : ℂ) : E × E × E :=
    (ξ z, fderiv ℝ ξ z (1 : ℂ), fderiv ℝ ξ z Complex.I)
  have hD : Continuous (fderiv ℝ ξ) := (contDiff_infty_iff_fderiv.1 hξ).2.continuous
  have hj : Continuous j :=
    hξ.continuous.prodMk ((hD.clm_apply continuous_const).prodMk (hD.clm_apply continuous_const))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hj.continuousOn
  have hjLp : MemLp j 4 μD :=
    MemLp.of_bound hj.aestronglyMeasurable C (hAE.mono fun z hz ↦ hC z (ball_subset_closedBall hz))
  let raw := hjLp.toLp j
  have hRaw : (raw : ℂ → E × E × E) =ᵐ[μD] jetD ξ := by
    filter_upwards [hjLp.coeFn_toLp, hAE] with z hraw hz
    rw [hraw]
    have hn : Floer.closedDisc ∈ 𝓝 z :=
      mem_of_superset (hOpen.mem_nhds hz) ball_subset_closedBall
    simp only [surfaceJet, compactDiscNorm, one_smul, fderivWithin_of_mem_nhds hn, j]
  have hMember : raw ∈ RealCompactDiscW1p (p := 4) planes := by
    unfold RealCompactDiscW1p SurfaceW1p
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    exact ⟨ξ, hξ.contDiffOn, hCompact, (fun _ ↦ hBoundary), hRaw⟩
  exact ⟨ξ, ⟨raw,hMember⟩, hξ, hCompact, hSupport, hValue, hRaw⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_oldRealCompactDisc_interior_value_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_oldRealCompactDisc_interior_value_bump
