module

public import JainFirst.Unconditional.ContinuationEndJets.FinalFrameTailBridge
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative

/-!
# Bounded ambient first jets of the two pieces, without a weight (roadmap R4b, generic layer)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

The retained frames of one breaking (`nonempty_negativeBreakingFrames_compact`, Assembly.lean) need a
bound on the ambient first derivative of the `K`-strip `w` and of the endpoint strip `u` on the whole
closed strip. Here this bound is derived WITHOUT any weight from the published master end-jet theorem
`exists_compactContinuation_endJets_of_witness` (continuation-analysis--end-jets), applied at both
ends with a pre-chosen `ZeroHEndRateWitness` of the final-time frame at each end chord:

* `exists_chordReadout_fderiv_bound`: the readout `z ↦ ι (g (chordParameter z.2))` of a smooth chord
  has bounded strip derivative (it does not depend on `s`);
* `exists_tail_fderiv_bound`: an exponentially decaying first jet of `ι ∘ u - ι ∘ g` at one end gives a
  bounded derivative of `ι ∘ u` on that end;
* `exists_firstJet_bound_of_witnesses`: a continuation strip, exact on both end rays with Lagrangian
  branes, with end-rate witnesses at both end chords, has bounded ambient first jet on the closed strip
  for EVERY smooth finite-dimensional readout.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.StageGluing.Frames.Transport
  (uniqueDiffOn_closedStrip' hasFDerivWithinAt_translate)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S₀" => Floer.closedStrip

section Readout

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The chord readout has bounded strip derivative.** -/
theorem exists_chordReadout_fderiv_bound (g : C(ChordInterval, M))
    (hg : ContMDiffOn 𝓘(ℝ) I ∞ (g ∘ chordParameter) (Icc 0 1)) (ι : M → V)
    (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    ∃ B : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ z‖ ≤ B := by
  let f : Point → V := fun z ↦ ι (g (chordParameter z.2))
  have hh : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ι (g (chordParameter t))) (Icc 0 1) :=
    (hι.comp_contMDiffOn hg).contDiffOn
  have hf : ContDiffOn ℝ ∞ f S₀ := hh.comp contDiff_snd.contDiffOn (fun z hz ↦ hz)
  have hcont : ContinuousOn (fun z ↦ fderivWithin ℝ f S₀ z) S₀ :=
    hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip' (by simp)
  let Kc : Set Point := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1
  have hKc : IsCompact Kc := isCompact_singleton.prod isCompact_Icc
  have hKcS : Kc ⊆ S₀ := fun z hz ↦ hz.2
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKcS)
  refine ⟨B, fun z hz ↦ ?_⟩
  have hz0 : ((z.1 + -z.1, z.2) : Point) ∈ S₀ := hz
  have hd : DifferentiableWithinAt ℝ f S₀ (z.1 + -z.1, z.2) :=
    (hf.differentiableOn (by simp)) _ hz0
  have htr := hasFDerivWithinAt_translate (-z.1) hd
  have he : (fun w : Point ↦ f (w.1 + -z.1, w.2)) = f := rfl
  rw [he] at htr
  rw [htr.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  refine hB _ ⟨?_, hz⟩
  simp

end Readout

section Tails

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **An exponentially decaying first jet at one end bounds the derivative there.** -/
theorem exists_tail_fderiv_bound {m : C(ChordInterval × ChordInterval, M)}
    (hm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) S₀) (g : C(ChordInterval, M))
    (hg : ContMDiffOn 𝓘(ℝ) I ∞ (g ∘ chordParameter) (Icc 0 1)) (ι : M → V)
    (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (out : Bool) {rate : ℝ} (hrate : 0 ≤ rate)
    (hdecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ 1 (fun z : Point ↦ ι (stripMap m z) - ι (g (chordParameter z.2)))
        S₀ (s, t)‖ ≤ C * Real.exp (-rate * |s|)) :
    ∃ L : ℝ, ∀ᶠ s in (if out then (atBot : Filter ℝ) else atTop), ∀ t ∈ Width,
      ‖fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t)‖ ≤ L := by
  obtain ⟨C, R, hC, _, hdec⟩ := hdecay
  obtain ⟨Bg, hBg⟩ := exists_chordReadout_fderiv_bound g hg ι hι
  have hu : ContDiffOn ℝ ∞ (ι ∘ stripMap m) S₀ := (hι.comp_contMDiffOn hm).contDiffOn
  have hh : ContDiffOn ℝ ∞ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ :=
    ((hι.comp_contMDiffOn hg).contDiffOn).comp contDiff_snd.contDiffOn (fun z hz ↦ hz)
  have hbound : ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      ‖fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t)‖ ≤ C + Bg := by
    intro s t ht hs
    have hz : ((s, t) : Point) ∈ S₀ := ht
    have hdu := (hu.differentiableOn (by simp)) _ hz
    have hdh := (hh.differentiableOn (by simp)) _ hz
    have hsub := hdu.hasFDerivWithinAt.sub hdh.hasFDerivWithinAt
    have hD : fderivWithin ℝ (fun z : Point ↦ ι (stripMap m z) - ι (g (chordParameter z.2))) S₀
        (s, t) = fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t) -
          fderivWithin ℝ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ (s, t) :=
      hsub.fderivWithin (uniqueDiffOn_closedStrip' _ hz)
    have h1 := hdec s t ht hs
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_closedStrip' _ hz), hD] at h1
    have hexp : Real.exp (-rate * |s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg s])
    have h2 : ‖fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t) -
        fderivWithin ℝ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ (s, t)‖ ≤ C :=
      h1.trans ((mul_le_of_le_one_right hC hexp))
    calc ‖fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t)‖
        ≤ ‖fderivWithin ℝ (ι ∘ stripMap m) S₀ (s, t) -
            fderivWithin ℝ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ (s, t)‖ +
          ‖fderivWithin ℝ (fun z : Point ↦ ι (g (chordParameter z.2))) S₀ (s, t)‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ C + Bg := add_le_add h2 (hBg _ hz)
  refine ⟨C + Bg, ?_⟩
  cases out
  · filter_upwards [eventually_ge_atTop R] with s hs t ht
    exact hbound s t ht (by simpa using hs)
  · filter_upwards [eventually_le_atBot (-R)] with s hs t ht
    exact hbound s t ht (by simpa using hs)

end Tails

section Witness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M}

/-- **Bounded ambient first jet from two end-rate witnesses.** A continuation strip whose datum is
exact on both end rays (with `Pout` at the output end, `Pin` at the input end), with Lagrangian
branes and end-rate witnesses of the final-time frames at both end chords, has bounded ambient first
jet on the whole closed strip, for every smooth finite-dimensional readout. -/
theorem exists_firstJet_bound_of_witnesses (hω : form.IsSymplectic)
    {D : ContinuationData form} {Pout Pin : StripData form}
    {lower upper : BraneData I M}
    [lower.model.Boundaryless] [upper.model.Boundaryless]
    [IsManifold lower.model ∞ lower.carrier] [IsManifold upper.model ∞ upper.carrier]
    {L₀ L₁ : Set M} (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hLowLag : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hUpLag : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    {sOut sIn : ℝ}
    (hExOut : D.ExactOnStripData Pout (cobordismFixedBoundary_endRay true sOut))
    (hExIn : D.ExactOnStripData Pin (cobordismFixedBoundary_endRay false sIn))
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (hLowOut : ∀ r ∈ cobordismFixedBoundary_endRay true sOut, lowerTrack (stripParameter r) = L₀)
    (hUpOut : ∀ r ∈ cobordismFixedBoundary_endRay true sOut, upperTrack (stripParameter r) = L₁)
    (hLowIn : ∀ r ∈ cobordismFixedBoundary_endRay false sIn, lowerTrack (stripParameter r) = L₀)
    (hUpIn : ∀ r ∈ cobordismFixedBoundary_endRay false sIn, upperTrack (stripParameter r) = L₁)
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (gOut : HamiltonianChord Pout L₀ L₁) (hgOut : output = gOut.val)
    (gIn : HamiltonianChord Pin L₀ L₁) (hgIn : input = gIn.val)
    {pOut : (chordFinalLowerBrane Pout lower).carrier} {qOut : upper.carrier}
    (hpOut : (chordFinalLowerBrane Pout lower).embedding pOut = gOut.val chordFinish)
    (hqOut : upper.embedding qOut = gOut.val chordFinish)
    (WOut : ZeroHEndRateWitness (finrank ℝ (chordFinalLowerBrane Pout lower).modelSpace)
      (chordFinalFrameData Pout hω) (chordFinalLowerBrane Pout lower).embedding upper.embedding true
      pOut qOut)
    {pIn : (chordFinalLowerBrane Pin lower).carrier} {qIn : upper.carrier}
    (hpIn : (chordFinalLowerBrane Pin lower).embedding pIn = gIn.val chordFinish)
    (hqIn : upper.embedding qIn = gIn.val chordFinish)
    (WIn : ZeroHEndRateWitness (finrank ℝ (chordFinalLowerBrane Pin lower).modelSpace)
      (chordFinalFrameData Pin hω) (chordFinalLowerBrane Pin lower).embedding upper.embedding false
      pIn qIn)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : M → V) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    ∃ B : ℝ, ∀ z ∈ S₀, ‖fderivWithin ℝ (ι ∘ stripMap u.map) S₀ z‖ ≤ B := by
  have hOut := (exists_compactContinuation_endJets_of_witness hω hL₀ hL₁ hLowLag hUpLag true hExOut
    hLowOut hUpOut u gOut (by simpa using hgOut) hpOut hqOut WOut).2.1 ι hι 1
  have hIn := (exists_compactContinuation_endJets_of_witness hω hL₀ hL₁ hLowLag hUpLag false hExIn
    hLowIn hUpIn u gIn (by simpa using hgIn) hpIn hqIn WIn).2.1 ι hι 1
  obtain ⟨LOut, hLOut⟩ := exists_tail_fderiv_bound u.smooth gOut.val gOut.property.2.2.1 ι hι true
    WOut.rate_pos.le hOut
  obtain ⟨LIn, hLIn⟩ := exists_tail_fderiv_bound u.smooth gIn.val gIn.property.2.2.1 ι hι false
    WIn.rate_pos.le hIn
  obtain ⟨B, -, hB⟩ := JainFirst.Native.StripAnalysis.exists_closedStrip_fderivWithin_bound_of_tails
    (((hι.comp_contMDiffOn u.smooth).contDiffOn).of_le (by simp)) ⟨LOut, by simpa using hLOut⟩
    ⟨LIn, by simpa using hLIn⟩
  exact ⟨B, hB⟩

end Witness

end JainFirst.Unconditional.ContinuationBreakingFrames
