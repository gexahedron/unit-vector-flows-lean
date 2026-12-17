module

public import JainFirst.NativeStripSeparatedWindows
import all JainFirst.StripBubble2Separation

/-! Exact one-profile energy capture rules out energy escaping into every
far native longitudinal window of the same sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Once an actual single limit consumes the native limiting total energy,
compact body convergence forces every far radius-two physical window to
have arbitrarily small mass, uniformly over its real centre. -/
theorem oneLevel_exterior_window_mass_small
    (u : ℕ → Strip P input output) (v : Strip P input output)
    (hEnergy : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 v.energy))
    (hBody : ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop (𝓝 (∫ z in K, v.complexDensity z))) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s| → (u n).longitudinalWindowMass s 2 < η := by
  intro η hη
  let K (k : ℕ) := complexStrip ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)
  have hVK : Tendsto (fun k ↦ v.energy - ∫ z in K k, v.complexDensity z) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ ↦ v.energy) atTop (𝓝 v.energy) := tendsto_const_nhds
    simpa only [K, sub_self] using hc.sub v.tendsto_native_ball_window_mass
  obtain ⟨k, hk⟩ := (hVK.eventually_lt_const (half_pos hη)).exists
  have hK : IsCompact (K k) := (isCompact_closedBall _ _).inter_left isClosed_complexStrip
  have hSub : K k ⊆ complexStrip := inter_subset_left
  have hTail : Tendsto (fun n ↦ ∫ z in (K k)ᶜ, (u n).complexDensity z)
      atTop (𝓝 (v.energy - ∫ z in K k, v.complexDensity z)) := by
    refine (hEnergy.sub (hBody (K k) hK hSub)).congr fun n ↦ ?_
    have h := integral_add_compl hK.measurableSet (u n).integrable_complexDensity
    rw [(u n).integral_complexDensity] at h
    linarith [h]
  let R : ℝ := (k : ℝ) + 4
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,?_⟩
  filter_upwards [hTail.eventually_lt_const (hk.trans (half_lt_self hη))] with n hn s hs
  have hWin : longitudinalWindow s 2 ⊆ (K k)ᶜ := by
    intro z hz hzk
    have hzk' : |z.re| ≤ (k : ℝ) + 1 :=
      (abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hzk.2)
    have hnear : |z.re - s| ≤ 2 := by
      obtain ⟨w,hw,rfl⟩ := hz
      change |((s : ℂ) + (1 : ℝ) • w).re - s| ≤ 2
      rw [one_smul,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
      exact (abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 hw.2)
    have htri : |s| ≤ |s - z.re| + |z.re| := by
      simpa only [sub_add_cancel] using abs_add_le (s - z.re) z.re
    rw [abs_sub_comm] at hnear
    dsimp [R] at hs
    linarith only [hs,htri,hzk',hnear]
  exact (setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg)
    (Eventually.of_forall hWin)).trans_lt hn

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_exterior_window_mass_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_exterior_window_mass_small
