module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripDomain

/-!
# Physical cutoff of a target-time support away from both actual faces

Continuity of the compactified strip gives one finite longitudinal window
for every closed time-target support disjoint from the two actual complete
chord faces. This is purely a localization statement. It does not assert
that a specified perturbation family admits that support.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem exists_fixedBoundary_supportedWindow_end (u : Strip A input output)
    (out : Bool) {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ t : ChordInterval, ((t : ℝ), (if out then output else input).val t) ∉ K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      (if out then s ≤ -R else R ≤ s) → (t, stripMap u.map (s, t)) ∉ K := by
  let q : ChordInterval := if out then chordStart else chordFinish
  let v (p : ChordInterval × ChordInterval) : ℝ × M := (p.2.val, u.map p)
  have hv : Continuous v := (continuous_subtype_val.comp continuous_snd).prodMk u.map.continuous
  have hq : ({q} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ v ⁻¹' Kᶜ := by
    rintro ⟨a, t⟩ ⟨ha, _⟩
    obtain rfl := mem_singleton_iff.mp ha
    change (t.val, u.map (q, t)) ∉ K
    cases out
    · simpa only [q, Bool.false_eq_true, ite_false, u.atInput] using hEnd t
    · simpa only [q, ite_true, u.atOutput] using hEnd t
  obtain ⟨V, W, hV, _, hqV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hK.isOpen_compl.preimage hv) hq
  have hVq : V ∈ 𝓝 q := hV.mem_nhds (hqV (mem_singleton q))
  have hFace (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : stripParameter s ∈ V) :
      (t, stripMap u.map (s, t)) ∉ K := by
    have hb := hVW (show (stripParameter s, chordParameter t) ∈ V ×ˢ W from
      ⟨hs, hCW (mem_univ _)⟩)
    change ((chordParameter t).val, stripMap u.map (s, t)) ∉ K at hb
    rwa [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)] at hb
  cases out
  · obtain ⟨r, hr⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually hVq)
    exact ⟨max 0 r, le_max_left _ _, fun s t ht hs ↦
      hFace s t ht (hr s ((le_max_right 0 r).trans hs))⟩
  · obtain ⟨r, hr⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually hVq)
    refine ⟨max 0 (-r), le_max_left _ _, fun s t ht hs ↦ hFace s t ht (hr s (hs.trans ?_))⟩
    simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-r))

/-- The preimage of a closed target-time support avoiding the two complete
actual end faces is confined longitudinally on the closed physical strip. -/
theorem exists_cobordismFixedBoundary_supportedWindow_of_endFaces (u : Strip A input output)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      ((t : ℝ), (if out then output else input).val t) ∉ K) :
    ∃ R > (0 : ℝ), ∀ z ∈ closedStrip, R ≤ |z.1| → (z.2, stripMap u.map z) ∉ K := by
  obtain ⟨r₀, hr₀, h₀⟩ := exists_fixedBoundary_supportedWindow_end u true hK (hEnd true)
  obtain ⟨r₁, hr₁, h₁⟩ := exists_fixedBoundary_supportedWindow_end u false hK (hEnd false)
  refine ⟨max r₀ r₁ + 1, by linarith [le_max_left r₀ r₁], fun z hz hR ↦ ?_⟩
  rcases le_total z.1 0 with hz₀ | hz₁
  · apply h₀ z.1 z.2 hz
    rw [abs_of_nonpos hz₀] at hR
    simp only [ite_true]
    linarith [le_max_left r₀ r₁]
  · apply h₁ z.1 z.2 hz
    rw [abs_of_nonneg hz₁] at hR
    simp only [Bool.false_eq_true, ite_false]
    linarith [le_max_right r₀ r₁]

end JainFirst.Pairwise
