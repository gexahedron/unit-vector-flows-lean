module

public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import JainFirst.StripLevelsMatching
import all JainFirst.Floer.Strip

/-!
# Actual tails in time–target chord neighbourhoods

The open neighbourhood can vary with chord time. Compactified continuity
places a whole compact time window in that neighbourhood on each end.
-/

public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The actual end graph over any compact set of times lies eventually inside
an open neighbourhood of the graph of its prescribed chord. -/
theorem Strip.exists_endGraph_mapsTo_of_isOpen (u : Strip D input output) (out : Bool)
    {K : Set ℝ} (hK : IsCompact K) {U : Set (ℝ × M)} (hU : IsOpen U)
    (hChord : ∀ t ∈ K, (t, (if out then output else input).val (chordParameter t)) ∈ U) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ K → (if out then s ≤ -R else R ≤ s) →
      (t, stripMap u.map (s, t)) ∈ U := by
  let q : ChordInterval := if out then chordStart else chordFinish
  let F : ChordInterval × ℝ → ℝ × M :=
    fun rt ↦ (rt.2, u.map (rt.1, chordParameter rt.2))
  have hF : Continuous F := continuous_snd.prodMk (u.map.continuous.comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
  have hqK : ({q} : Set ChordInterval) ×ˢ K ⊆ F ⁻¹' U := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    obtain rfl := mem_singleton_iff.mp hr
    change (t, u.map (q, chordParameter t)) ∈ U
    cases out
    · simpa only [q, Bool.false_eq_true, ite_false, u.atInput] using hChord t ht
    · simpa only [q, ite_true, u.atOutput] using hChord t ht
  obtain ⟨V, W, hV, _, hqV, hKW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hF) hqK
  have hVq : V ∈ 𝓝 q := hV.mem_nhds (hqV (mem_singleton q))
  cases out
  · obtain ⟨r, hr⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually hVq)
    refine ⟨max 0 r, le_max_left _ _, fun s t ht hs ↦ ?_⟩
    exact hVW (show (stripParameter s, t) ∈ V ×ˢ W from
      ⟨hr s ((le_max_right 0 r).trans hs), hKW ht⟩)
  · obtain ⟨r, hr⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually hVq)
    refine ⟨max 0 (-r), le_max_left _ _, fun s t ht hs ↦ ?_⟩
    have hr' : -(max 0 (-r)) ≤ r := by
      simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-r))
    exact hVW (show (stripParameter s, t) ∈ V ×ˢ W from
      ⟨hr s (hs.trans hr'), hKW ht⟩)

/-- A structure frozen only on an open chord graph neighbourhood agrees with
its reference at every point of the actual strip tail on that time window. -/
theorem Strip.exists_end_structure_eq_on_chordGraph (u : Strip D input output) (out : Bool)
    {K : Set ℝ} (hK : IsCompact K) {U : Set (ℝ × M)} (hU : IsOpen U)
    (hChord : ∀ t ∈ K, (t, (if out then output else input).val (chordParameter t)) ∈ U)
    (J₀ : SmoothAlmostComplexStructure I M)
    (hJ : ∀ p ∈ U, D.complexStructure.tangentEndomorphism p = J₀.toEndomorphism p.2) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ K → (if out then s ≤ -R else R ≤ s) →
      D.complexStructure.tangentEndomorphism (t, stripMap u.map (s, t)) =
        J₀.toEndomorphism (stripMap u.map (s, t)) := by
  obtain ⟨R, hR, hEnd⟩ := u.exists_endGraph_mapsTo_of_isOpen out hK hU hChord
  exact ⟨R, hR, fun s t ht hs ↦ hJ _ (hEnd s t ht hs)⟩

end JainFirst.Floer
