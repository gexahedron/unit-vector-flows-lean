module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Floer.StripOrbitEnergy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! Longitudinal L² is preserved by the literal continuation splice.
The two unbounded pieces keep their original parametrizations, up to the
specified longitudinal translation. Only the finite splice rectangle is
estimated by smoothness; no finite energy of the preglue is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "ds" => ((1, 0) : Point)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Translation preserves the ambient longitudinal L² derivative on the
original strip measure. The translation is applied to the physical map. -/
theorem longitudinal_memLp_two_translate (f : Point → A)
    (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hL : MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν) (a : ℝ) :
    MemLp (fun z ↦ fderiv ℝ (fun q : Point ↦ f (q + (a, 0))) z ds) 2 ν := by
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  apply MemLp.ae_eq ?_ (hL.comp_measurePreserving (measurePreserving_stripTranslate a))
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hShift : z + (a, 0) ∈ Floer.openStrip := by
    change z.2 + 0 ∈ Ioo (0 : ℝ) 1
    simpa only [add_zero] using hz
  have hd := (hf.contDiffAt (stripClosed_mem_nhds hShift)).differentiableAt (by simp)
  have ht : HasFDerivAt (fun q : Point ↦ q + (a, 0))
      (ContinuousLinearMap.id ℝ Point) z := (hasFDerivAt_id z).add_const _
  symm
  change fderiv ℝ (f ∘ fun q : Point ↦ q + (a, 0)) z ds =
    fderiv ℝ f (z + (a, 0)) ds
  rw [(hd.hasFDerivAt.comp z ht).fderiv, ContinuousLinearMap.comp_id]

/-- A smooth map which agrees with two maps having L² longitudinal
derivatives outside a finite rectangle has the same L² property. -/
theorem longitudinal_memLp_two_of_two_tails (f fLeft fRight : Point → A)
    (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hLeft : MemLp (fun z ↦ fderiv ℝ fLeft z ds) 2 ν)
    (hRight : MemLp (fun z ↦ fderiv ℝ fRight z ds) 2 ν)
    (a b : ℝ)
    (hEqLeft : ∀ z ∈ Floer.closedStrip, z.1 ≤ a → f z = fLeft z)
    (hEqRight : ∀ z ∈ Floer.closedStrip, b ≤ z.1 → f z = fRight z) :
    MemLp (fun z ↦ fderiv ℝ f z ds) 2 ν := by
  let K : Set Point := Icc (min a b - 1) (max a b + 1) ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd : ContinuousOn (fun z : Point ↦ fderivWithin ℝ f Floer.closedStrip z ds)
      Floer.closedStrip :=
    (hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply continuousOn_const
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hd.mono (fun _ hz ↦ hz.2))
  have hμ : ν K < (∞ : ℝ≥0∞) :=
    ((Measure.restrict_apply_le _ _) : ν K ≤ volume K).trans_lt hK.measure_lt_top
  have hCompact := memLp_indicator_const (μ := ν) 2
    hK.isClosed.measurableSet.nullMeasurableSet |M| (Or.inr hμ.ne)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hreg : ContDiffOn ℝ 1 f Floer.openStrip :=
    (hf.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hm : AEStronglyMeasurable (fun z : Point ↦ fderiv ℝ f z ds) ν :=
    ((hreg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).aestronglyMeasurable ho.measurableSet
  apply ((hLeft.norm.add hRight.norm).add hCompact).of_le hm
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  change ‖fderiv ℝ f z ds‖ ≤
    ‖(‖fderiv ℝ fLeft z ds‖ + ‖fderiv ℝ fRight z ds‖) +
      K.indicator (fun _ ↦ |M|) z‖
  by_cases hzK : z ∈ K
  · rw [indicator_of_mem hzK, Real.norm_of_nonneg (by positivity),
      ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact (hM z hzK).trans ((le_abs_self M).trans
      (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))))
  · rw [indicator_of_notMem hzK, add_zero, Real.norm_of_nonneg (by positivity)]
    have hOutside : z.1 < min a b - 1 ∨ max a b + 1 < z.1 := by
      by_contra! h
      exact hzK ⟨⟨h.1, h.2⟩, Ioo_subset_Icc_self hz⟩
    rcases hOutside with hL | hR
    · have hza : z.1 < a := by linarith [min_le_left a b]
      have he : f =ᶠ[𝓝 z] fLeft := by
        filter_upwards [stripClosed_mem_nhds hz,
          continuous_fst.continuousAt.eventually_lt continuousAt_const hza] with q hq hqa
        exact hEqLeft q hq hqa.le
      rw [he.fderiv_eq]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have hzb : b < z.1 := by linarith [le_max_right a b]
      have he : f =ᶠ[𝓝 z] fRight := by
        filter_upwards [stripClosed_mem_nhds hz,
          continuousAt_const.eventually_lt continuous_fst.continuousAt hzb] with q hq hqb
        exact hEqRight q hq hqb.le
      rw [he.fderiv_eq]
      exact le_add_of_nonneg_left (norm_nonneg _)

end JainFirst.Unconditional.ContinuationFiniteEnergy
