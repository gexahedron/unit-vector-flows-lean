module

public import JainFirst.Unconditional.FixedContinuationEnergy.TailSmooth
public import JainFirst.Floer.StripParameterTopology

/-! A fixed coordinate takes the open unit interval to the whole strip.
Use the original compactification at each of its two ends. -/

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


def stretch (x : ℝ) : ℝ := (1-x)⁻¹ - x⁻¹

theorem stretch_smooth {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ stretch x := by
  have h₀ := hx.1.ne'
  have h₁ := (sub_pos.mpr hx.2).ne'
  unfold stretch
  fun_prop (disch := assumption)

theorem stretch_left : Tendsto stretch (𝓝[>] 0) atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2-b)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx h
  have hx' : 2-b ≤ x⁻¹ := hx
  have hle : (1-x)⁻¹ ≤ (1/2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith [show x < 1/2 from h])
  unfold stretch
  norm_num at hle
  linarith

theorem stretch_right : Tendsto stretch (𝓝[<] 1) atTop := by
  have hr : Tendsto (fun x : ℝ ↦ 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : ContinuousWithinAt (fun x : ℝ ↦ 1-x) (Iio 1) 1 := by fun_prop
      simpa using ht.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  refine (tendsto_neg_atBot_atTop.comp (stretch_left.comp hr)).congr ?_
  intro x
  simp [stretch]

def lengthAt (x : ℝ) : ChordInterval :=
  if x ≤ 0 then chordStart else if 1 ≤ x then chordFinish else stripParameter (stretch x)

theorem lengthAt_left {x : ℝ} (hx : x ≤ 0) : lengthAt x = chordStart :=
  ite_eq_left hx

theorem lengthAt_right {x : ℝ} (hx : 1 ≤ x) : lengthAt x = chordFinish := by
  simp [lengthAt,hx,not_le.mpr (zero_lt_one.trans_le hx)]

theorem lengthAt_middle {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    lengthAt x = stripParameter (stretch x) := by
  simp [lengthAt,not_le.mpr hx.1,not_le.mpr hx.2]

theorem lengthAt_continuous : Continuous lengthAt := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact continuousAt_const.congr (eventually_lt_nhds hx |>.mono fun p h ↦
      (lengthAt_left h.le).symm)
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_,continuousWithinAt_Ioi_iff_Ici.mp ?_⟩
    · exact continuousWithinAt_const.congr (fun _ h ↦ lengthAt_left h) (lengthAt_left le_rfl)
    rw [ContinuousWithinAt,lengthAt_left le_rfl]
    refine (stripParameter_tendsto_atBot.comp stretch_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with y h k
    exact (lengthAt_middle ⟨h,k⟩).symm
  rcases lt_trichotomy x 1 with h | rfl | h
  · apply (continuous_stripParameter.continuousAt.comp (stretch_smooth ⟨hx,h⟩).continuousAt).congr
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0:ℝ) 1 from ⟨hx,h⟩)] with y hy
    exact (lengthAt_middle hy).symm
  · refine continuousAt_iff_continuous_left_right.mpr ⟨continuousWithinAt_Iio_iff_Iic.mp ?_,?_⟩
    · rw [ContinuousWithinAt,lengthAt_right le_rfl]
      refine (stripParameter_tendsto_atTop.comp stretch_right).congr' ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
        with y hy k
      exact (lengthAt_middle ⟨k,hy⟩).symm
    exact continuousWithinAt_const.congr (fun _ hy ↦ lengthAt_right hy) (lengthAt_right le_rfl)
  exact continuousAt_const.congr (eventually_gt_nhds h |>.mono fun p hp ↦
    (lengthAt_right hp.le).symm)

def nearEnd (x : ℝ) : ℝ := x*(1-x)/(1-2*x)

theorem nearEnd_smooth {x : ℝ} (h : x < 1/2) : ContDiffAt ℝ ∞ nearEnd x := by
  have hn : 1-2*x ≠ 0 := by linarith
  unfold nearEnd
  fun_prop (disch := assumption)

theorem nearEnd_pos {x : ℝ} (h : x < 1/2) :
    0 < nearEnd x ↔ 0 < x := by
  have hn : 0 < 1-2*x := by linarith
  have hm : 0 < 1-x := by linarith
  rw [nearEnd,lt_div_iff₀ hn,zero_mul,mul_pos_iff_of_pos_right hm]

theorem nearEnd_eq {x : ℝ} (h : x < 1/2) (hp : 0 < x) :
    -(nearEnd x)⁻¹ = stretch x := by
  have hn : 1-2*x ≠ 0 := by linarith
  have hm : 1-x ≠ 0 := by linarith
  unfold stretch nearEnd
  field_simp
  ring

theorem nearEnd_eq' {x : ℝ} (h : 1/2 < x) (hp : x < 1) :
    (nearEnd (1-x))⁻¹ = stretch x := by
  have he := nearEnd_eq (x := 1-x) (by linarith) (by linarith)
  rw [stretch,sub_sub_cancel] at he
  unfold stretch
  linarith

end JainFirst.Unconditional.FixedContinuationEnergy
