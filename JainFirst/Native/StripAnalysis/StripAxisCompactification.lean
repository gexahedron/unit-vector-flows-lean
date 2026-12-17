module

public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.StripEndConvergence

/-! Continuous limits extend over exactly the native compactified longitudinal axis. -/

public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

/-- Extend a continuous coefficient on the real line to the native chord interval
when its two limits are known. -/
theorem exists_stripAxisCompactification
    {V : Type*} [MetricSpace V] {f : ℝ → V} (hf : Continuous f)
    {l r : V} (hl : Tendsto f atBot (𝓝 l)) (hr : Tendsto f atTop (𝓝 r)) :
    ∃ g : C(ChordInterval, V), (∀ s, g (stripParameter s) = f s) ∧
      g chordStart = l ∧ g chordFinish = r := by
  have hL : TendstoUniformlyOn (fun (s t : ℝ) ↦ f s) (fun _ ↦ l) atBot (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with s hs t ht
    simpa only [dist_comm] using hs
  have hR : TendstoUniformlyOn (fun (s t : ℝ) ↦ f s) (fun _ ↦ r) atTop (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hr ε hε] with s hs t ht
    simpa only [dist_comm] using hs
  obtain ⟨F, hF, hL₀, hR₀⟩ := exists_continuous_stripCompactification
    (hf.comp continuous_fst).continuousOn hL hR
  let g : C(ChordInterval, V) :=
    ⟨fun t ↦ F (stripEndHomeomorph.symm t, chordStart),
      F.continuous.comp (stripEndHomeomorph.symm.continuous.prodMk continuous_const)⟩
  have h (s : ℝ) : stripEndHomeomorph.symm (stripParameter s) = s :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have h₀ : stripEndHomeomorph.symm chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have h₁ : stripEndHomeomorph.symm chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  refine ⟨g, fun s ↦ ?_, ?_, ?_⟩
  · change F (stripEndHomeomorph.symm (stripParameter s), chordStart) = f s
    rw [h]
    exact hF s chordStart
  · change F (stripEndHomeomorph.symm chordStart, chordStart) = l
    rw [h₀, hL₀]
  · change F (stripEndHomeomorph.symm chordFinish, chordStart) = r
    rw [h₁, hR₀]

end JainFirst.Native.StripAnalysis

