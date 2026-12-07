module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessEquation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import JainFirst.Analysis.StripExponentialLp
import all JainFirst.Native.StripAnalysis.SmoothMembership

/-! Patch the actual exterior and central coordinate readers on open
overlaps. Their equality is forced by the literal tube's injectivity;
no interpolation or alternate boundary chart is used. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)

/-- The three local recovery domains overlap at both seam positions.
The common inverse glues smoothly with all supplied pointwise
properties, in particular the original trace-plane memberships. -/
theorem exists_patched_original_strip_coordinate
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tube : Point → E → M) (target : Point → M) {r : ℝ}
    (hInj : ∀ z ∈ Floer.closedStrip, InjOn (tube z) (ball (0 : E) r))
    (valid : Point → E → Prop)
    (L C R : Point → E)
    (hL : ContDiffOn ℝ ∞ L (Floer.closedStrip ∩ {z | z.1 < -1}))
    (hC : ContDiffOn ℝ ∞ C (Floer.closedStrip ∩ {z | |z.1| ≤ 2}))
    (hR : ContDiffOn ℝ ∞ R (Floer.closedStrip ∩ {z | 1 < z.1}))
    (vL : ∀ z ∈ Floer.closedStrip, z.1 < -1 →
      L z ∈ ball (0 : E) r ∧ tube z (L z) = target z ∧ valid z (L z))
    (vC : ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
      C z ∈ ball (0 : E) r ∧ tube z (C z) = target z ∧ valid z (C z))
    (vR : ∀ z ∈ Floer.closedStrip, 1 < z.1 →
      R z ∈ ball (0 : E) r ∧ tube z (R z) = target z ∧ valid z (R z)) :
    ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
      (∀ z ∈ Floer.closedStrip, ξ z ∈ ball (0 : E) r ∧ tube z (ξ z) = target z ∧ valid z (ξ z)) ∧
      EqOn ξ L (Floer.closedStrip ∩ {z | z.1 < -1}) ∧
      EqOn ξ C (Floer.closedStrip ∩ {z | |z.1| ≤ 2}) ∧
      EqOn ξ R (Floer.closedStrip ∩ {z | 1 < z.1}) := by
  let ξ (z : Point) := if z.1 < -(3/2 : ℝ) then L z else if (3/2 : ℝ) < z.1 then R z else C z
  have leftEq : EqOn ξ L (Floer.closedStrip ∩ {z | z.1 < -1}) := by
    intro z hz
    obtain ⟨hstrip, hside⟩ := hz
    change z.1 < -1 at hside
    by_cases h : z.1 < -(3/2 : ℝ)
    · simp [ξ, h]
    · have hnot : ¬ (3/2 : ℝ) < z.1 := by linarith
      have hmiddle : |z.1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨hCmem,hCeq,_⟩ := vC z hstrip hmiddle
      obtain ⟨hLmem,hLeq,_⟩ := vL z hstrip hside
      simpa only [ξ,ite_eq_right h,ite_eq_right hnot] using hInj z hstrip hCmem hLmem (hCeq.trans hLeq.symm)
  have rightEq : EqOn ξ R (Floer.closedStrip ∩ {z | 1 < z.1}) := by
    intro z hz
    obtain ⟨hstrip, hside⟩ := hz
    change 1 < z.1 at hside
    have hnot : ¬ z.1 < -(3/2 : ℝ) := by linarith
    by_cases h : (3/2 : ℝ) < z.1
    · simp [ξ, hnot, h]
    · have hmiddle : |z.1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨hCmem,hCeq,_⟩ := vC z hstrip hmiddle
      obtain ⟨hRmem,hReq,_⟩ := vR z hstrip hside
      simpa only [ξ,ite_eq_right hnot,ite_eq_right h] using hInj z hstrip hCmem hRmem (hCeq.trans hReq.symm)
  have centerEq : EqOn ξ C (Floer.closedStrip ∩ {z | |z.1| ≤ 2}) := by
    intro z hz
    obtain ⟨hstrip, hmiddle⟩ := hz
    change |z.1| ≤ 2 at hmiddle
    by_cases h : z.1 < -(3/2 : ℝ)
    · have hs : z.1 < -1 := by linarith
      obtain ⟨hCmem,hCeq,_⟩ := vC z hstrip hmiddle
      obtain ⟨hLmem,hLeq,_⟩ := vL z hstrip hs
      simpa only [ξ,ite_eq_left h] using hInj z hstrip hLmem hCmem (hLeq.trans hCeq.symm)
    · by_cases hr : (3/2 : ℝ) < z.1
      · have hs : 1 < z.1 := by linarith
        obtain ⟨hCmem,hCeq,_⟩ := vC z hstrip hmiddle
        obtain ⟨hRmem,hReq,_⟩ := vR z hstrip hs
        simpa only [ξ,ite_eq_right h,ite_eq_left hr] using hInj z hstrip hRmem hCmem (hReq.trans hCeq.symm)
      · simp [ξ,h,hr]
  refine ⟨ξ,?_,?_,leftEq,centerEq,rightEq⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro z _
    by_cases hn : z.1 < -1
    · let U : Set Point := Prod.fst ⁻¹' Iio (-1 : ℝ)
      have hs : Floer.closedStrip ∩ U ⊆ Floer.closedStrip ∩ {x | x.1 < -1} :=
        fun _ hz ↦ ⟨hz.1, hz.2⟩
      exact ⟨U,isOpen_Iio.preimage continuous_fst,hn,(hL.mono hs).congr (leftEq.mono hs)⟩
    · by_cases hp : 1 < z.1
      · let U : Set Point := Prod.fst ⁻¹' Ioi (1 : ℝ)
        have hs : Floer.closedStrip ∩ U ⊆ Floer.closedStrip ∩ {x | 1 < x.1} :=
          fun _ hz ↦ ⟨hz.1, hz.2⟩
        exact ⟨U,isOpen_Ioi.preimage continuous_fst,hp,(hR.mono hs).congr (rightEq.mono hs)⟩
      · let U : Set Point := Prod.fst ⁻¹' Ioo (-2 : ℝ) 2
        have hU : z ∈ U := by
          change z.1 ∈ Ioo (-2 : ℝ) 2
          exact ⟨by linarith [le_of_not_gt hn],by linarith [le_of_not_gt hp]⟩
        have hs : Floer.closedStrip ∩ U ⊆ Floer.closedStrip ∩ {x | |x.1| ≤ 2} :=
          fun x hx ↦ ⟨hx.1, abs_le.2 ⟨hx.2.1.le,hx.2.2.le⟩⟩
        exact ⟨U,isOpen_Ioo.preimage continuous_fst,hU,(hC.mono hs).congr (centerEq.mono hs)⟩
  · intro z hz
    by_cases hn : z.1 < -1
    · rw [leftEq ⟨hz,hn⟩]
      exact vL z hz hn
    · by_cases hp : 1 < z.1
      · rw [rightEq ⟨hz,hp⟩]
        exact vR z hz hp
      · have hm : |z.1| ≤ 2 := abs_le.2
          ⟨by linarith [le_of_not_gt hn],by linarith [le_of_not_gt hp]⟩
        rw [centerEq ⟨hz,hm⟩]
        exact vC z hz hm

open NativeInterface.V2 in
/-- The two raw first derivatives of a patched reader are those of its
local readers. Compare their genuine weighted jets at the same points;
the central interval need not be estimated in a different weight. -/
theorem patched_original_strip_jet_bound
    {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (δ K : ℝ) (ξ L C R : Point → E) (e : Point → A)
    (hL : EqOn ξ L (Floer.closedStrip ∩ {z | z.1 < -1}))
    (hC : EqOn ξ C (Floer.closedStrip ∩ {z | |z.1| ≤ 2}))
    (hR : EqOn ξ R (Floer.closedStrip ∩ {z | 1 < z.1}))
    (jL : ∀ z ∈ Floer.closedStrip, z.1 < -1 →
      ‖stripJet δ L z‖ ≤ K * ‖stripJet δ e z‖)
    (jC : ∀ z ∈ Floer.closedStrip, |z.1| ≤ 2 →
      ‖stripJet δ C z‖ ≤ K * ‖stripJet δ e z‖)
    (jR : ∀ z ∈ Floer.closedStrip, 1 < z.1 →
      ‖stripJet δ R z‖ ≤ K * ‖stripJet δ e z‖) :
    ∀ z ∈ Floer.closedStrip, ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖ := by
  intro z hz
  have transfer {b : Point → E} (h : ξ =ᶠ[𝓝[Floer.closedStrip] z] b)
      (hb : ‖stripJet δ b z‖ ≤ K * ‖stripJet δ e z‖) :
      ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖ := by
    have hv := h.eq_of_nhdsWithin hz
    have hd := h.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
    simpa only [stripJet,hv,hd] using hb
  by_cases hn : z.1 < -1
  · apply transfer (b := L) ?_ (jL z hz hn)
    filter_upwards [self_mem_nhdsWithin,
      continuous_fst.continuousWithinAt.tendsto.eventually (Iio_mem_nhds hn)]
      with y hy hy'
    exact hL ⟨hy, hy'⟩
  · by_cases hp : 1 < z.1
    · apply transfer (b := R) ?_ (jR z hz hp)
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hp)]
        with y hy hy'
      exact hR ⟨hy, hy'⟩
    · have hM : z.1 ∈ Ioo (-2 : ℝ) 2 :=
        ⟨by linarith [le_of_not_gt hn],by linarith [le_of_not_gt hp]⟩
      apply transfer (b := C) ?_ (jC z hz (abs_le.2 ⟨hM.1.le,hM.2.le⟩))
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Ioo_mem_nhds hM.1 hM.2)]
        with y hy hy'
      exact hC ⟨hy,abs_le.2 ⟨hy'.1.le,hy'.2.le⟩⟩

open NativeInterface.V2 in
/-- Only the exterior derivatives need a quantitative estimate.
The smooth middle is on a compact physical window at the same weight. -/
theorem memLp_patched_original_jet_of_exterior_bounds
    {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (δ K : ℝ) (hK : 0 ≤ K) (ξ L R : Point → E) (e : Point → A)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (he : MemLp (stripJet δ e) 4 (volume.restrict Floer.openStrip))
    (hL : EqOn ξ L (Floer.closedStrip ∩ {z | z.1 < -1}))
    (hR : EqOn ξ R (Floer.closedStrip ∩ {z | 1 < z.1}))
    (jL : ∀ z ∈ Floer.closedStrip, z.1 < -1 →
      ‖stripJet δ L z‖ ≤ K * ‖stripJet δ e z‖)
    (jR : ∀ z ∈ Floer.closedStrip, 1 < z.1 →
      ‖stripJet δ R z‖ ≤ K * ‖stripJet δ e z‖) :
    MemLp (stripJet δ ξ) 4 (volume.restrict Floer.openStrip) := by
  let S : Set Point := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hs : S ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  have hc := Native.StripAnalysis.stripJet_continuousOn (hξ.of_le (by simp)) δ
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn (hc.mono hs)
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hSM := memLp_indicator_const (μ := volume.restrict Floer.openStrip)
    4 hS.isClosed.measurableSet.nullMeasurableSet M
      (Or.inr (((Measure.restrict_apply_le _ S).trans_lt hS.measure_lt_top).ne))
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hcOpen := hc.mono (show Floer.openStrip ⊆ Floer.closedStrip from
    fun _ hz ↦ Ioo_subset_Icc_self hz)
  refine (hSM.add (he.norm.const_mul K)).mono' (hcOpen.aestronglyMeasurable hOpen.measurableSet) ?_
  filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
  have hz' : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have termPos : 0 ≤ K * ‖stripJet δ e z‖ := mul_nonneg hK (norm_nonneg _)
  change ‖stripJet δ ξ z‖ ≤ S.indicator (fun _ ↦ M) z + K * ‖stripJet δ e z‖
  by_cases hSz : z ∈ S
  · rw [indicator_of_mem hSz]
    exact ((hB z hSz).trans (le_max_left _ _)).trans (le_add_of_nonneg_right termPos)
  · rw [indicator_of_notMem hSz, zero_add]
    have transfer {b : Point → E} (h : ξ =ᶠ[𝓝[Floer.closedStrip] z] b)
        (hb : ‖stripJet δ b z‖ ≤ K * ‖stripJet δ e z‖) :
        ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖ := by
      have hv := h.eq_of_nhdsWithin hz'
      have hd := h.fderivWithin_eq_of_mem (𝕜 := ℝ) hz'
      simpa only [stripJet,hv,hd] using hb
    by_cases hn : z.1 < -2
    · have hleft : z.1 < -1 := hn.trans (by norm_num)
      apply transfer (b := L) ?_ (jL z hz' hleft)
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Iio_mem_nhds hleft)]
        with y hy hy'
      exact hL ⟨hy,hy'⟩
    · have htwo : 2 < z.1 := lt_of_not_ge (fun h ↦ hSz ⟨⟨le_of_not_gt hn,h⟩,hz'⟩)
      have hright : 1 < z.1 := one_lt_two.trans htwo
      apply transfer (b := R) ?_ (jR z hz' hright)
      filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hright)]
        with y hy hy'
      exact hR ⟨hy,hy'⟩

end JainFirst.Pairwise.OrdinaryStagePreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.exists_patched_original_strip_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.exists_patched_original_strip_coordinate

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.patched_original_strip_jet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.patched_original_strip_jet_bound

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.memLp_patched_original_jet_of_exterior_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.memLp_patched_original_jet_of_exterior_bounds
