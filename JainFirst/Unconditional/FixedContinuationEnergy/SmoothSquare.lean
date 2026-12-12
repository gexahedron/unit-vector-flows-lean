module

public import JainFirst.Unconditional.FixedContinuationEnergy.Readout

/-! Smoothness up to the corners for every retained strip with the
given full end jets. The input and output may vary across the width. -/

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

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {low high : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem extended_smooth (ι : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    (u : ContinuationStrip D low high input output)
    (hi : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) Width)
    (ho : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) Width)
    {δ : ℝ} (hj : ContinuationStripFullEndJets u δ) :
    ContMDiff 𝓘(ℝ, Point) I ∞ (extended u.map) := by
  obtain ⟨rp,rn,hp,hn,_,_,hpJ,hnJ,_⟩ := hj
  have hi' := (ι.contMDiff.comp_contMDiffOn hi).contDiffOn
  have ho' := (ι.contMDiff.comp_contMDiffOn ho).contDiffOn
  have hu := (ι.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  apply ι.isSmoothEmbedding.contMDiff_iff_comp.mpr
  apply ContDiff.contMDiff
  apply extended_readout ι u.map output input u.atOutput u.atInput ho' hi' hu
  · apply Rapid.of_exp (hu.sub (ho'.comp contDiffOn_snd fun _ ht ↦ ht)) hn
    intro j
    obtain ⟨C,R,_,hR,h⟩ := hnJ.1 ι ι.contMDiff j
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop R] with s hs
    intro t ht
    simpa only [neg_one_mul, abs_neg, abs_of_nonneg (hR.trans hs),Function.comp_apply] using
      h (-s) t ht (neg_le_neg hs)
  · apply Rapid.of_exp (hu.sub (hi'.comp contDiffOn_snd fun _ ht ↦ ht)) hp
    intro j
    obtain ⟨C,R,_,hR,h⟩ := hpJ.1 ι ι.contMDiff j
    refine ⟨C,?_⟩
    filter_upwards [eventually_ge_atTop R] with s hs
    intro t ht
    simpa only [one_mul, abs_of_nonneg (hR.trans hs),Function.comp_apply] using h s t ht hs

end JainFirst.Unconditional.FixedContinuationEnergy
