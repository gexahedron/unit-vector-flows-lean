module

public import JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling

/-! Each surviving one-splice mark has a punctured neighborhood in only its own cut image. -/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

private theorem mark_ne_one {n : ℕ} (d : Domain n) (g : DiscAutomorphism)
    (hout : g.toFun (d.puncture 0) = 1) (i : Fin n) : g.toFun (d.puncture i.succ) ≠ 1 := by
  intro he
  have h0 : d.puncture 0 ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary 0)
  have hi : d.puncture i.succ ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ)
  exact i.succ_ne_zero (V4.polygonDomain_puncture_injective d (g.inverse.1.injOn hi h0 (he.trans hout.symm)))

private theorem continuousAt_cutNorm (d : Domain p) (a : Fin p) (r : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt (fun z ↦ ‖rootOffset d a r z‖) z :=
  ((contDiffAt_inverseCayley hz).continuousAt.sub continuousAt_const).norm

variable (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)

local notation "P" => parentCutImageWithMargin d a r
local notation "Q" => childCutImage d e a hc r hr

private theorem parent_exclusive_of_large {z : ℂ}
    (hz : z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface)
    (h : outerRadius d a r < ‖rootOffset d a r z‖) :
    z ∈ P \ Q :=
  ⟨(mem_parentCutImageWithMargin_iff d e a hc r hr hr').2
      ⟨hz, (innerRadiusWithMargin_lt_outer d a r (hr'.trans (by norm_num))).trans h⟩,
    fun hzQ ↦ (not_lt_of_ge h.le) ((mem_childCutImage_iff d e a hc r hr hr').1 hzQ).2⟩

private theorem child_exclusive_of_small {z : ℂ}
    (hz : z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface)
    (h : ‖rootOffset d a r z‖ < innerRadiusWithMargin d a r) :
    z ∈ Q \ P :=
  ⟨(mem_childCutImage_iff d e a hc r hr hr').2
      ⟨hz, h.trans (innerRadiusWithMargin_lt_outer d a r (hr'.trans (by norm_num)))⟩,
    fun hzP ↦ (not_lt_of_ge h.le) ((mem_parentCutImageWithMargin_iff d e a hc r hr hr').1 hzP).2⟩

theorem parentCutImageWithMargin_exclusive_input (i : Fin p) (hi : i ≠ a) :
    P \ Q ∈ 𝓝[(mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface]
      ((outputFrame d).toFun (d.puncture i.succ)) := by
  let z := (outputFrame d).toFun (d.puncture i.succ)
  have hz : z ≠ 1 := mark_ne_one d _ (outputFrame_output d) i
  have hlarge : outerRadius d a r < ‖rootOffset d a r z‖ := parent_mark_outside d a r hr hr' ⟨i, hi⟩
  have hf := ((continuousAt_cutNorm d a r hz).continuousWithinAt
    (s := (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface)).tendsto
  filter_upwards [self_mem_nhdsWithin, hf.eventually (Ioi_mem_nhds hlarge)] with w hw h
  exact parent_exclusive_of_large d e a hc r hr hr' hw h

theorem childCutImage_exclusive_input (i : Fin c) :
    Q \ P ∈ 𝓝[(mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface]
      ((childGauge d e a hc r hr).toFun (e.puncture i.succ)) := by
  let z := (childGauge d e a hc r hr).toFun (e.puncture i.succ)
  have hz : z ≠ 1 := mark_ne_one e _ (childGauge_output d e a hc r hr) i
  have hsmall : ‖rootOffset d a r z‖ < innerRadiusWithMargin d a r := child_mark_inside_margin d e a hc r hr i
  have hf := ((continuousAt_cutNorm d a r hz).continuousWithinAt
    (s := (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface)).tendsto
  filter_upwards [self_mem_nhdsWithin, hf.eventually (Iio_mem_nhds hsmall)] with w hw h
  exact child_exclusive_of_small d e a hc r hr hr' hw h

theorem parentCutImageWithMargin_exclusive_output :
    P \ Q ∈ 𝓝[(mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface] (1 : ℂ) := by
  let b : ℂ := (cutCenter d a r : ℂ)
  let N (z : ℂ) := I * (1 + z) - b * (1 - z)
  let U := {z : ℂ | outerRadius d a r * ‖1 - z‖ < ‖N z‖}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by dsimp only [N]; fun_prop)
  have h1 : (1 : ℂ) ∈ U := by
    change outerRadius d a r * ‖1 - (1 : ℂ)‖ < ‖I * (1 + 1) - b * (1 - 1)‖
    simp only [sub_self, norm_zero, mul_zero, sub_zero, norm_mul, norm_I, one_mul]
    apply norm_pos_iff.mpr
    norm_num
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h1)] with z hz hcut
  have hne : z ≠ 1 := by
    intro he
    apply hz.2
    exact ⟨0, (mergedDomain_output d e a hc r hr _).trans he.symm⟩
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrad : rootOffset d a r z = N z / (1 - z) := by
    change I * (1 + z) / (1 - z) - b = (I * (1 + z) - b * (1 - z)) / (1 - z)
    field_simp
  apply parent_exclusive_of_large d e a hc r hr hr' hz
  rw [hrad, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hd)]
  exact hcut

end JainFirst.NativeInterface.V2.MarkedAffineSplice

