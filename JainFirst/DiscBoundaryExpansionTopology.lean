module

public import JainFirst.DiscBoundaryExpansionRadial
public import JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.DiscBoundaryExpansionRadial
import all JainFirst.DiscBoundaryExpansionBoundary
import JainFirst.Floer.V4.RelativeRescaling
import Mathlib.Topology.Sequences
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! The cluster values over a removed puncture lie on exactly its assigned closed arc. -/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

theorem expandPoint_eq_radialMap {n : ℕ} (d : PolygonDomain n) (z : ℂ) :
    expandPoint d z = radialMap d.angle (rotationAngle d) z := by
  unfold expandPoint radialMap PolygonDomain.puncture
  rfl

@[simp] theorem norm_expandPoint {n : ℕ} (d : PolygonDomain n) (z : ℂ) :
    ‖expandPoint d z‖ = ‖z‖ := by
  rw [expandPoint_eq_radialMap, norm_radialMap]

theorem continuousAt_expandPoint {n : ℕ} (d : PolygonDomain n) {z : ℂ}
    (hz : z ∈ d.surface) : ContinuousAt (expandPoint d) z := by
  have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
  have hi (i : Fin (n + 1)) : z ≠ Complex.exp ((d.angle i : ℂ) * I) := by
    intro h
    exact hz.2 ⟨i, h.symm⟩
  have he : expandPoint d = radialMap d.angle (rotationAngle d) :=
    funext (expandPoint_eq_radialMap d)
  rw [he]
  exact continuousAt_radialMap d.angle (rotationAngle d) hn hi

theorem expandPoint_bijOn_openDisc {n : ℕ} (d : PolygonDomain n) :
    BijOn (expandPoint d) openDisc openDisc := by
  have he : expandPoint d = radialMap d.angle (rotationAngle d) :=
    funext (expandPoint_eq_radialMap d)
  have ho : openDisc = {z : ℂ | ‖z‖ < 1} := by ext z; simp [openDisc]
  rw [he, ho]
  exact radialMap_bijOn_openDisc d.angle (rotationAngle d)

theorem punctureArg_mem_half_interval {z p : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ ≤ 1) :
    (1 - z / p).arg ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hq : ‖z / p‖ ≤ 1 := by simpa only [norm_div, hp, div_one] using hz
  have hre : 0 ≤ (1 - z / p).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (z / p)]
  exact abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)

/-- Every cluster value above a removed puncture lies in its prescribed end interval. -/
theorem expandPoint_puncture_cluster {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {z : ℕ → ℂ} (hz : ∀ k, z k ∈ d.surface)
    (hzlim : Tendsto z atTop (𝓝 (d.puncture i))) {y : ℂ}
    (hylim : Tendsto (fun k ↦ expandPoint d (z k)) atTop (𝓝 y)) :
    y ∈ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) '' Icc (beginAngle d i) (endAngle d i) := by
  have hp (j : Fin (n + 1)) : ‖d.puncture j‖ = 1 := by simp [PolygonDomain.puncture]
  have ha (k : ℕ) : (1 - z k / d.puncture i).arg ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    punctureArg_mem_half_interval (hp i) (mem_closedBall_zero_iff.mp (hz k).1)
  obtain ⟨c, hc, φ, hφ, hcφ⟩ := isCompact_Icc.tendsto_subseq ha
  have hzφ := hzlim.comp hφ.tendsto_atTop
  have hj (j : Fin (n + 1)) (hji : j ≠ i) : Tendsto
      (fun k ↦ (1 - z (φ k) / d.puncture j).arg) atTop
      (𝓝 ((1 - d.puncture i / d.puncture j).arg)) := by
    have hcj : ContinuousAt (fun w : ℂ ↦ (1 - w / d.puncture j).arg) (d.puncture i) := by
      exact ContinuousAt.comp (f := fun w : ℂ ↦ 1 - w / d.puncture j)
        (x := d.puncture i)
        (Complex.continuousAt_arg (one_sub_div_mem_slitPlane (hp j) (hp i).le
          ((V4.polygonDomain_puncture_injective d).ne hji.symm))) (by fun_prop)
    exact hcj.tendsto.comp hzφ
  have hs : Tendsto (fun k ↦ ∑ j ∈ Finset.univ.erase i, (1 - z (φ k) / d.puncture j).arg)
      atTop (𝓝 (∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg)) :=
    tendsto_finsetSum _ fun j hjmem ↦ hj j (Finset.mem_erase.mp hjmem).1
  have hsum : Tendsto (fun k ↦ ∑ j, (1 - z (φ k) / d.puncture j).arg) atTop
      (𝓝 (c + ∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg)) := by
    convert hcφ.add hs using 1
    funext k
    exact (Finset.add_sum_erase Finset.univ
      (fun j ↦ (1 - z (φ k) / d.puncture j).arg) (Finset.mem_univ i)).symm
  have hconst : Tendsto (fun _ : ℕ ↦ rotationAngle d) atTop (𝓝 (rotationAngle d)) :=
    tendsto_const_nhds
  have hphase := (Complex.continuous_ofReal.tendsto _).comp
    (hconst.sub (hsum.div_const (n + 1 : ℝ)))
  have hf := hzφ.mul ((Complex.continuous_exp.tendsto _).comp (hphase.mul_const I))
  have hy : y = d.puncture i * Complex.exp (((rotationAngle d -
      (c + ∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg) /
        (n + 1 : ℝ) : ℝ) : ℂ) * I) :=
    tendsto_nhds_unique (hylim.comp hφ.tendsto_atTop) hf
  let t := beginAngle d i + (Real.pi / 2 - c) / (n + 1 : ℝ)
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · dsimp [t]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hc.2) hN.le)
  · dsimp [t]
    rw [endAngle]
    have hdiv := div_le_div_of_nonneg_right (show Real.pi / 2 - c ≤ Real.pi by
      linarith [hc.1]) hN.le
    linarith
  · let S := c + ∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg
    have hangle : d.angle i + (rotationAngle d - S / (n + 1 : ℝ)) = t := by
      dsimp [S, t]
      linarith [puncture_expansion_angle d i c]
    rw [hy]
    change Complex.exp ((t : ℂ) * I) = d.puncture i *
      Complex.exp (((rotationAngle d - S / (n + 1 : ℝ) : ℝ) : ℂ) * I)
    rw [PolygonDomain.puncture, ← Complex.exp_add,
      show (d.angle i : ℂ) * I + (((rotationAngle d - S / (n + 1 : ℝ) : ℝ) : ℂ) * I) =
        (((d.angle i + (rotationAngle d - S / (n + 1 : ℝ)) : ℝ) : ℂ) * I) by
          push_cast; ring,
      hangle]

end JainFirst.DiscBoundaryExpansion
