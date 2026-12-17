module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
public import JainFirst.Floer.StripLongitudinalShift

/-!
# Weighted differences from the literal continuation preglues

On each exterior the actual preglue is exactly one of its original levels.
The autonomous translate remains a native strip with the same full chords,
so the published native end-jet theorem applies to that translate itself.
The centre is never assumed to solve the equation on its splice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M V A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {P Pouter : StripData form} {L₀ L₁ L₀outer L₁outer : Set M}
  {lower upper : ChordInterval → Set M} {δ R : ℝ}

/-- Every same-ended native continuation strip has finite original weighted
ambient difference from the negative preglue. The endpoint-jet hypotheses
refer to the actual original levels and actual candidate strip. -/
theorem negativePreglue_ambientDifference_memLp
    {input : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input.val x.val) (u : Strip P x y)
    (hPreg : NegativeBreakingPreglueAtLength C w u R)
    (v : ContinuationStrip K lower upper input.val y.val)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ContinuationStripFullEndJets v δ)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hu : ∃ rate > δ,
      AmbientTailJets (i ∘ stripMap (u.longitudinalShift R).map)
        (fun z : Point ↦ i (y.val (chordParameter z.2))) true rate)
    (p : ℝ≥0∞) :
    MemLp (stripJet δ (fun z : Point ↦
      i (stripMap v.map z) - i (stripMap (negativeBreakingPreglue C w u R) z))) p μ := by
  obtain ⟨rv, hrv, hvEnd⟩ := ambientTailJets_of_continuationFullEndJets v hv i hi
  obtain ⟨rw, hrw, hwEnd⟩ := ambientTailJets_of_continuationFullEndJets w hw i hi
  obtain ⟨ru, hru, huEnd⟩ := hu
  let rate := min rv (min rw ru)
  have hr : δ < rate := lt_min hrv (lt_min hrw hru)
  let f : Point → A := i ∘ stripMap v.map
  let g : Point → A := i ∘ stripMap (negativeBreakingPreglue C w u R)
  let ends (out : Bool) (z : Point) := i ((if out then y.val else input.val) (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip := (hi.comp_contMDiffOn v.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g Floer.closedStrip := (hi.comp_contMDiffOn hPreg.smooth).contDiffOn
  have he (out : Bool) : ContDiffOn ℝ ∞ (ends out) Floer.closedStrip := by
    cases out
    · exact ((hi.comp_contMDiffOn input.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
    · exact ((hi.comp_contMDiffOn y.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
  have hfEnd (out : Bool) : AmbientTailJets f (ends out) out rate :=
    (hvEnd out).mono_rate (min_le_left _ _)
  have hgEnd (out : Bool) : AmbientTailJets g (ends out) out rate := by
    cases out
    · apply AmbientTailJets.of_eventually_equal
        ((hwEnd false).mono_rate ((min_le_right rv _).trans (min_le_left rw ru)))
        (a := -(R / 2) + 1)
      intro z hz hza
      exact congrArg i (hPreg.central z hz hza.le)
    · apply AmbientTailJets.of_eventually_equal
        (huEnd.mono_rate ((min_le_right rv _).trans (min_le_right rw ru)))
        (a := R / 2 + 1)
      intro z hz hza
      change z.1 < -(R / 2 + 1) at hza
      have hzg : z.1 ≤ -(R / 2) - 1 := by linarith
      change i (stripMap (negativeBreakingPreglue C w u R) z) =
        i (stripMap (u.longitudinalShift R).map z)
      rw [hPreg.beyond z hz hzg, Strip.longitudinalShift_map, stripMap_compactStripShift]
      congr 2
      exact Prod.ext rfl (add_zero _)
  exact memLp_difference_of_common_profile_jets f g ends hf hg he hr hfEnd hgEnd p

/-- The positive preglue has the same weighted membership, with its original
autonomous level translated by the prescribed negative neck length. -/
theorem positivePreglue_ambientDifference_memLp
    {output : HamiltonianChord Pouter L₀outer L₁outer}
    {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output.val) (u : Strip P y x)
    (hPreg : PositiveBreakingPreglueAtLength C w u R)
    (v : ContinuationStrip K lower upper y.val output.val)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ContinuationStripFullEndJets v δ)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hu : ∃ rate > δ,
      AmbientTailJets (i ∘ stripMap (u.longitudinalShift (-R)).map)
        (fun z : Point ↦ i (y.val (chordParameter z.2))) false rate)
    (p : ℝ≥0∞) :
    MemLp (stripJet δ (fun z : Point ↦
      i (stripMap v.map z) - i (stripMap (positiveBreakingPreglue C w u R) z))) p μ := by
  obtain ⟨rv, hrv, hvEnd⟩ := ambientTailJets_of_continuationFullEndJets v hv i hi
  obtain ⟨rw, hrw, hwEnd⟩ := ambientTailJets_of_continuationFullEndJets w hw i hi
  obtain ⟨ru, hru, huEnd⟩ := hu
  let rate := min rv (min rw ru)
  have hr : δ < rate := lt_min hrv (lt_min hrw hru)
  let f : Point → A := i ∘ stripMap v.map
  let g : Point → A := i ∘ stripMap (positiveBreakingPreglue C w u R)
  let ends (out : Bool) (z : Point) := i ((if out then output.val else y.val) (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip := (hi.comp_contMDiffOn v.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g Floer.closedStrip := (hi.comp_contMDiffOn hPreg.smooth).contDiffOn
  have he (out : Bool) : ContDiffOn ℝ ∞ (ends out) Floer.closedStrip := by
    cases out
    · exact ((hi.comp_contMDiffOn y.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
    · exact ((hi.comp_contMDiffOn output.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
  have hfEnd (out : Bool) : AmbientTailJets f (ends out) out rate :=
    (hvEnd out).mono_rate (min_le_left _ _)
  have hgEnd (out : Bool) : AmbientTailJets g (ends out) out rate := by
    cases out
    · apply AmbientTailJets.of_eventually_equal
        (huEnd.mono_rate ((min_le_right rv _).trans (min_le_right rw ru)))
        (a := R / 2 + 1)
      intro z hz hza
      change i (stripMap (positiveBreakingPreglue C w u R) z) =
        i (stripMap (u.longitudinalShift (-R)).map z)
      rw [hPreg.beyond z hz hza.le, Strip.longitudinalShift_map, stripMap_compactStripShift]
      congr 2
      ext <;> simp [sub_eq_add_neg]
    · apply AmbientTailJets.of_eventually_equal
        ((hwEnd true).mono_rate ((min_le_right rv _).trans (min_le_left rw ru)))
        (a := 1 - R / 2)
      intro z hz hza
      change z.1 < -(1 - R / 2) at hza
      have hzg : z.1 ≤ R / 2 - 1 := by linarith
      exact congrArg i (hPreg.central z hz hzg)
  exact memLp_difference_of_common_profile_jets f g ends hf hg he hr hfEnd hgEnd p

end JainFirst.Unconditional.ContinuationNearbyCoordinates
