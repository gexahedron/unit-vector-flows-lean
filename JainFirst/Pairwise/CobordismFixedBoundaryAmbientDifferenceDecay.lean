module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Native.StripAnalysis.DecayingMembership

/-! The two literal limiting points cancel in the ambient first jet of
a pair of same-ended native strips, even when their interior data differ. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Tail" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- End readouts with a common limiting point at each end give the exact
ambient first-jet decay needed by native recovery. Rate and limiting points
are common inputs; the cut positions and amplitudes may differ. -/
theorem exists_cobordismFixedBoundary_sameEndAmbientDifference_firstJetDecay
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (u v : Point → M)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ v closedStrip)
    (x : Bool → M) {rate : ℝ}
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I u (x out) out rate)
    (hvEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I v (x out) out rate) :
    let b : Point → W := fun z ↦ i (v z) - i (u z)
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖ ≤ C * Real.exp (-(rate * |z.1|)) := by
  let f := i ∘ v
  let g := i ∘ u
  let E₀ (out : Bool) (_ : Point) := i (x out)
  have hf : ContDiffOn ℝ ∞ f closedStrip := (hi.comp_contMDiffOn hv).contDiffOn
  have hg : ContDiffOn ℝ ∞ g closedStrip := (hi.comp_contMDiffOn hu).contDiffOn
  have hfEnd (out : Bool) (k : ℕ) {w : Point → M}
      (h : CobordismFixedBoundaryEndReadoutJets I w (x out) out rate) :
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip,
        (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ i (w z) - E₀ out z) closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|) := by
    obtain ⟨C, hC, hJ⟩ := h W i hi k
    cases out
    · obtain ⟨a, ha⟩ := eventually_atTop.1 (show ∀ᶠ s in (atTop : Filter ℝ), _ from hJ)
      refine ⟨C, |a|, hC, abs_nonneg _, fun z hz hs ↦ ?_⟩
      exact ha z.1 ((le_abs_self a).trans hs) z.2 hz
    · obtain ⟨a, ha⟩ := eventually_atBot.1 (show ∀ᶠ s in (atBot : Filter ℝ), _ from hJ)
      refine ⟨C, |a|, hC, abs_nonneg _, fun z hz hs ↦ ?_⟩
      exact ha z.1 (hs.trans (neg_abs_le a)) z.2 hz
  change ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
    ‖(f - g) z‖ + ‖fderivWithin ℝ (f - g) closedStrip z‖ ≤ C * Real.exp (-(rate * |z.1|))
  simp only [← neg_mul]
  apply exists_strip_firstJet_decay_of_jets (f - g) rate
  apply exists_stripDifference_jet_decay f g E₀ hf hg (fun _ ↦ contDiffOn_const) rate
  · intro out k
    exact hfEnd out k (hvEnd out)
  · intro out k
    exact hfEnd out k (huEnd out)

/-- For any smaller growing weight, the ambient displacement of the two
same-ended smooth maps has the actual finite weighted jet norm. -/
theorem memLp_cobordismFixedBoundary_sameEndAmbientDifference
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (u v : Point → M)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ v closedStrip)
    (x : Bool → M) {δ rate : ℝ} (hδ : δ < rate)
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I u (x out) out rate)
    (hvEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I v (x out) out rate)
    (p : ℝ≥0∞) :
    MemLp (stripJet δ (fun z : Point ↦ i (v z) - i (u z))) p (volume.restrict openStrip) := by
  let b : Point → W := fun z ↦ i (v z) - i (u z)
  have hb : ContDiffOn ℝ ∞ b closedStrip :=
    ((hi.comp_contMDiffOn hv).contDiffOn).sub ((hi.comp_contMDiffOn hu).contDiffOn)
  obtain ⟨C, R, _, _, hD⟩ :=
    exists_cobordismFixedBoundary_sameEndAmbientDifference_firstJetDecay i hi u v hu hv x huEnd hvEnd
  apply memLp_stripJet_of_exp_decay (C := C) (R := R) hδ b (hb.of_le (by simp)) ?_ p
  intro z hz hR
  let D := fderivWithin ℝ b closedStrip z
  have hn : ‖(b z, D (1,0), D (0,1))‖ ≤ ‖b z‖ + ‖D‖ := by
    simp only [Prod.norm_def, max_le_iff]
    refine ⟨le_add_of_nonneg_right (norm_nonneg _), ?_, ?_⟩
    · exact (D.le_opNorm ((1,0) : Point)).trans (by rw [Prod.norm_def]; norm_num)
    · exact (D.le_opNorm ((0,1) : Point)).trans (by rw [Prod.norm_def]; norm_num)
  exact hn.trans (hD z hz hR)

end JainFirst.Pairwise
