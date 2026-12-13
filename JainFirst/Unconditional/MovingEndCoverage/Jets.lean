module

public import JainFirst.Unconditional.MovingCompositionCoverage.Shift
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetNativeEndJets

/-! The two shifts may differ. Returning to the original chart does not change either exterior. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M} {δ : ℝ}

  {K₁ K₂ : ContinuationData form}
  {l₁ h₁ l₂ h₂ : ChordInterval → Set M}

/-- The two common end profiles cancel separately. The centre need only be
smooth with the literal translated exterior formulas. -/
theorem end_ambientDifference_memLp
    {x y : HamiltonianChord P L₀ L₁} {m : C(ChordInterval,M)}
    (u : ContinuationStrip K₁ l₁ h₁ m y.val)
    (w : ContinuationStrip K₂ l₂ h₂ x.val m)
    (v : ContinuationStrip K lower upper x.val y.val)
    (hu : ContinuationStripFullEndJets u δ)
    (hw : ContinuationStripFullEndJets w δ)
    (hv : ContinuationStripFullEndJets v δ)
    (m : Point → M) (hm : ContMDiffOn 𝓘(ℝ,Point) I ∞ m Floer.closedStrip)
    (B : ℝ) (hb : ∀ z ∈ Floer.closedStrip, |z.1| ≥ B → m z = stripMap v.map z)
    (R Q l r : ℝ)
    (g : Point → M) (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ g Floer.closedStrip)
    (hleft : ∀ z ∈ Floer.closedStrip, z.1 ≤ -l →
      g z = stripMap u.map (z + (R,0)))
    (hright : ∀ z ∈ Floer.closedStrip, r ≤ z.1 →
      g z = stripMap w.map (z - (Q,0)))
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) (p : ℝ≥0∞) :
    MemLp (stripJet δ (fun z : Point ↦ i (m z) - i (g z))) p μ := by
  obtain ⟨rv, hrv, hvEnd⟩ := ambientTailJets_of_continuationFullEndJets v hv i hi
  obtain ⟨ru, hru, huEnd⟩ := ambientTailJets_of_continuationFullEndJets u hu i hi
  obtain ⟨rw, hrw, hwEnd⟩ := ambientTailJets_of_continuationFullEndJets w hw i hi
  let rate := min rv (min ru rw)
  have hr : δ < rate := lt_min hrv (lt_min hru hrw)
  let ends (out : Bool) (z : Point) := i ((if out then y.val else x.val) (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ (i ∘ m) Floer.closedStrip :=
    (hi.comp_contMDiffOn hm).contDiffOn
  have he (out : Bool) : ContDiffOn ℝ ∞ (ends out) Floer.closedStrip := by
    cases out
    · exact ((hi.comp_contMDiffOn x.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
    · exact ((hi.comp_contMDiffOn y.property.2.2.1).contDiffOn).comp
        contDiffOn_snd (fun _ hz ↦ hz)
  have hgEnd (out : Bool) : AmbientTailJets (i ∘ g) (ends out) out rate := by
    cases out
    · have h := (hwEnd false).longitudinal (-Q) (by intro z; simp)
      apply AmbientTailJets.of_eventually_equal
        (h.mono_rate ((min_le_right rv _).trans (min_le_right ru rw))) (a := r)
      intro z hz hza
      simp only [Function.comp_apply, hright z hz hza.le, sub_eq_add_neg, Prod.neg_mk, neg_zero]
    · have h := (huEnd true).longitudinal R (by intro z; simp)
      apply AmbientTailJets.of_eventually_equal
        (h.mono_rate ((min_le_right rv _).trans (min_le_left ru rw))) (a := l)
      intro z hz hza
      exact congrArg i (hleft z hz hza.le)
  have hmEnd (out : Bool) : AmbientTailJets (i ∘ m) (ends out) out rate := by
    apply AmbientTailJets.of_eventually_equal ((hvEnd out).mono_rate (min_le_left _ _)) (a := B)
    intro z hz h
    apply congrArg i
    apply hb z hz
    cases out
    · exact le_trans (show B < z.1 from h).le (le_abs_self _)
    · exact le_trans (show B ≤ -z.1 by change z.1 < -B at h; linarith) (neg_le_abs _)
  exact memLp_difference_of_common_profile_jets (i ∘ m) (i ∘ g) ends hf
    (hi.comp_contMDiffOn hg).contDiffOn he hr
    hmEnd hgEnd p

end JainFirst.Unconditional.ContinuationNearbyCoordinates
