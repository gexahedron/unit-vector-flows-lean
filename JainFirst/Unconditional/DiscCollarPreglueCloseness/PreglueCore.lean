module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.TimeTransfer
public import JainFirst.Native.NativeDiscFacePreglueCompactification
public import JainFirst.Native.NativeDiscFacePreglueFibre

/-! The exact native preglue reads the original marked disc on every
fixed rescaled compact, with no hypothesis about an actual strip. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁} {upper : Bool}

theorem nativePreglueRescaledCoreUniform
    (hω : form.IsSymplectic) (d : AttachedDisc x upper) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0)) {R : ℝ} :
    TendstoUniformlyOn
      (fun n z ↦ stripMap (compactifiedMap hω.isNondegenerate d s (hε n))
        (rescaledPoint upper s (ε n) z))
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) atTop
      (upperHalfPlane ∩ closedBall (0 : ℂ) R) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro η hη
  obtain ⟨δ,hδ,hFlow⟩ := actualBoundaryFlow_uniform (D := D) hω false η hη
  have he : Tendsto (fun n ↦ ε n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε₀.mul_const R
  filter_upwards [he.eventually_lt_const (lt_min (by norm_num : (0 : ℝ) < 1 / 8) hδ)]
    with n hn z hz
  have hnorm : ε n * ‖z‖ ≤ ε n * R :=
    mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz.2) (hε n).le
  have hCore : ‖((ε n : ℝ) : ℂ) * z‖ ≤ 1 / 8 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hε n)]
    exact (hnorm.trans (hn.le.trans (min_le_left _ _)))
  let p := rescaledPoint upper s (ε n) z
  have hp : p ∈ closedStrip := rescaledPoint_mem_closedStrip upper s (hε n) hz.1 hCore
  have htime : |p.2 - sideTime upper| ≤ ε n * ‖z‖ := by
    have H := (abs_im_le_norm z)
    change |(rescaledPoint upper s (ε n) z).2 - sideTime upper| ≤ _
    cases upper
    · simpa only [rescaledPoint,sideTime,Bool.false_eq_true,ite_false,sub_zero,abs_mul,
        abs_of_pos (hε n)] using mul_le_mul_of_nonneg_left H (hε n).le
    · rw [show (rescaledPoint true s (ε n) z).2 - sideTime true = -(ε n * z.im) by
        simp only [rescaledPoint,sideTime,ite_true]; ring,abs_neg,abs_mul,abs_of_pos (hε n)]
      exact mul_le_mul_of_nonneg_left H (hε n).le
  let q := d.disc ((d.mark : ℂ) * standardCayley z)
  have hside : sideTime upper ∈ Icc (0 : ℝ) 1 := by cases upper <;> norm_num [sideTime]
  change dist q (stripMap (compactifiedMap hω.isNondegenerate d s (hε n)) p) < η
  rw [dist_comm,compactifiedMap_stripMap hω.isNondegenerate d s (hε n) hp]
  change dist (chordFlow D (sideTime upper) p.2
    (d.disc ((d.mark : ℂ) * discCoordinate upper s (ε n) p))) q < η
  rw [discCoordinate_rescaled_core upper s (hε n) z hCore]
  let q₀ := chordFlow D (sideTime upper) 0 q
  have h := hFlow p.2 (sideTime upper) hp hside q₀ q₀
    (htime.trans_lt (hnorm.trans_lt (hn.trans_le (min_le_right _ _)))) (by rwa [dist_self])
  change dist (chordFlow D 0 p.2 q₀) (chordFlow D 0 (sideTime upper) q₀) < η at h
  simpa only [q₀,chordFlow_trans D hω.isNondegenerate,chordFlow_self] using h

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePreglueRescaledCoreUniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePreglueRescaledCoreUniform
