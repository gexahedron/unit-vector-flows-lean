module

public import JainFirst.Unconditional.FixedContinuationEnergy.SmoothSquare
public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea
import all JainFirst.StripRelativeClassSmooth

/-! Exhaust the compact square by closed windows. The vertical edges have
zero planar measure, even when the end maps are nonconstant. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

def cut (n : ℕ) : ℝ := (1/4) * (1 / (n+1 : ℝ))

theorem cut_positive (n : ℕ) : 0 < cut n := by
  unfold cut
  positivity

theorem cut_small (n : ℕ) : cut n ≤ 1 - cut n := by
  have he : 1 / (n+1 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simp
  unfold cut
  linarith

theorem cut_limit : Tendsto cut atTop (𝓝 (0:ℝ)) := by
  unfold cut
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/4 : ℝ)

theorem cut_left : Tendsto (fun n ↦ stretch (cut n)) atTop atBot :=
  stretch_left.comp (tendsto_nhdsWithin_iff.mpr ⟨cut_limit,
    Eventually.of_forall fun n ↦ cut_positive n⟩)

theorem cut_limit' : Tendsto (fun n ↦ 1-cut n) atTop (𝓝 (1:ℝ)) := by
  simpa using cut_limit.const_sub (1:ℝ)

theorem cut_right : Tendsto (fun n ↦ stretch (1-cut n)) atTop atTop :=
  stretch_right.comp (tendsto_nhdsWithin_iff.mpr ⟨cut_limit',
    Eventually.of_forall fun n ↦ sub_lt_self _ (cut_positive n)⟩)

theorem integral_cut {f : Point → ℝ} (hf : IntegrableOn f unitSquare) :
    Tendsto (fun n ↦ ∫ z in Icc (cut n) (1-cut n) ×ˢ Width, f z) atTop
      (𝓝 (∫ z in unitSquare, f z)) := by
  let U := Ioo (0:ℝ) 1 ×ˢ Width
  have he : U =ᵐ[volume] unitSquare := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc (by filter_upwards with x using Iff.rfl)
  have hsub (n) : Icc (cut n) (1-cut n) ×ˢ Width ⊆ U :=
    prod_mono (fun _ hx ↦ ⟨(cut_positive n).trans_le hx.1,
      hx.2.trans_lt (sub_lt_self _ (cut_positive n))⟩) Subset.rfl
  have hc : AECover ((volume : Measure Point).restrict U) atTop
      (fun n ↦ Icc (cut n) (1-cut n) ×ˢ Width) := by
    refine ⟨ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Icc)
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc.prod measurableSet_Icc⟩
    filter_upwards [cut_limit.eventually (gt_mem_nhds hz.1.1),
      cut_limit'.eventually (lt_mem_nhds hz.1.2)] with n ha hb
    exact ⟨⟨le_of_lt ha,le_of_lt hb⟩,hz.2⟩
  have hfi : IntegrableOn f U := hf.mono_set (prod_mono Ioo_subset_Icc_self Subset.rfl)
  rw [← setIntegral_congr_set he]
  simpa only [Measure.restrict_restrict_of_subset (hsub _)] using
    hc.integral_tendsto_of_countably_generated hfi

end JainFirst.Unconditional.FixedContinuationEnergy
