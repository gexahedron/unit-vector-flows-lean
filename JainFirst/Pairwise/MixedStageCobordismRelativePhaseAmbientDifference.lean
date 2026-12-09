module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import JainFirst.Native.StripAnalysis.DifferenceDecay
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles

/-! Common true fixed-boundary endpoint profiles give decay of the
actual ambient difference and derivative, with cancellation of the
same real chord end. No norm-closeness assumption is used. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)

private theorem mixedStageCobordismRelativePhase_readoutJets_cut
    {v : Point → M} {x : M} {rate : ℝ} (out : Bool)
    (h : CobordismFixedBoundaryEndReadoutJets I v x out rate) (k : ℕ) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖iteratedFDerivWithin ℝ k (fun z ↦ i (v z) - i x) closedStrip z‖ ≤
        B * Real.exp (-rate * |z.1|) := by
  obtain ⟨B,hB,hTail⟩ := h W i i.contMDiff k
  cases out
  · have hh : ∀ᶠ s in (atTop : Filter ℝ), ∀ t ∈ Width,
        ‖iteratedFDerivWithin ℝ k (fun z ↦ i (v z) - i x) closedStrip (s,t)‖ ≤
          B * Real.exp (-rate * |s|) := hTail
    obtain ⟨R,hR⟩ := eventually_atTop.1 hh
    exact ⟨B,|R|,hB,abs_nonneg _,fun z hz hs ↦ hR z.1 ((le_abs_self R).trans hs) z.2 hz⟩
  · have hh : ∀ᶠ s in (atBot : Filter ℝ), ∀ t ∈ Width,
        ‖iteratedFDerivWithin ℝ k (fun z ↦ i (v z) - i x) closedStrip (s,t)‖ ≤
          B * Real.exp (-rate * |s|) := hTail
    obtain ⟨R,hR⟩ := eventually_atBot.1 hh
    exact ⟨B,|R|,hB,abs_nonneg _,fun z hz hs ↦ hR z.1 (hs.trans (neg_abs_le R)) z.2 hz⟩

/-- Two original compactified maps with a common true constant value at
each end have first-jet decay of their actual ambient difference once
their independently derived physical end profiles use the same rate. -/
theorem exists_mixedStageCobordismRelativePhase_ambientDifference_firstJet
    (u v : C(Square,M)) (x : Bool → M) {rate : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) closedStrip)
    (hEndu : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (x out) out rate)
    (hEndv : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap v) (x out) out rate) :
    let e := fun z : Point ↦ i (stripMap v z) - i (stripMap u z)
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ B * Real.exp (-rate * |z.1|) := by
  let f := i ∘ stripMap v
  let g := i ∘ stripMap u
  let ends (out : Bool) (_ : Point) := i (x out)
  have hf : ContDiffOn ℝ ∞ f closedStrip := (i.contMDiff.comp_contMDiffOn hv).contDiffOn
  have hg : ContDiffOn ℝ ∞ g closedStrip := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  exact exists_strip_firstJet_decay_of_jets (f - g) rate <|
    exists_stripDifference_jet_decay f g ends hf hg (fun _ ↦ contDiffOn_const) rate
      (fun b k ↦ mixedStageCobordismRelativePhase_readoutJets_cut i b (hEndv b) k)
      (fun b k ↦ mixedStageCobordismRelativePhase_readoutJets_cut i b (hEndu b) k)

end JainFirst.Pairwise
