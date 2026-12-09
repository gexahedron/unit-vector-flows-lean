module

public import JainFirst.Floer.V5.Native.Compactness2Necks
public import JainFirst.StripLevelsMatching

/-! # Global strip confinement from shrinking slices and the actual output -/

public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Floer

/-- If all slices shrink uniformly and the negative end of each map tends to
the same isolated intersection, the whole path remains uniformly close to it.
The starting point for the finite-interval argument may depend on the map
and the slice being examined. -/
theorem whole_strip_tendsto_of_slice_width_atOutput {M : Type*} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdisc : IsDiscrete (L₀ ∩ L₁)) (p : ↥(L₀ ∩ L₁))
    (U : ℕ → C(ℝ × ChordInterval, M))
    (hBoundary : ∀ n s, U n (s, 0) ∈ L₀ ∧ U n (s, 1) ∈ L₁)
    (hOutput : ∀ n, Tendsto (fun s : ℝ ↦ (U n).curry s) atBot
      (𝓝 (ContinuousMap.const ChordInterval (p : M))))
    (hWidth : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ s t,
      dist (U n (s, t)) (U n (s, 0)) < δ) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s t, dist (U n (s, t)) p < ε := by
  obtain ⟨Ω, hΩ, hpΩ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hdisc p p.property
  have hp : (p : M) ∈ Ω := by
    have hm : (p : M) ∈ ({(p : M)} : Set M) := mem_singleton _
    rw [← hpΩ] at hm
    exact hm.1
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.1 hΩ (p : M) hp
  have hSep (q : ↥(L₀ ∩ L₁)) (hq : q ≠ p) : R ≤ dist (p : M) (q : M) := by
    by_contra! h
    have hm : (q : M) ∈ Ω ∩ (L₀ ∩ L₁) :=
      ⟨hBall (by rwa [mem_ball, dist_comm]), q.property⟩
    rw [hpΩ, mem_singleton_iff] at hm
    exact hq (Subtype.ext hm)
  intro ε hε
  let η := min ε (R / 3)
  have hη : 0 < η := lt_min hε (by positivity)
  have hsep (q : ↥(L₀ ∩ L₁)) (hq : q ≠ p) : 3 * η ≤ dist (p : M) (q : M) :=
    (by dsimp only [η]; linarith [min_le_right ε (R / 3)] : 3 * η ≤ R).trans (hSep q hq)
  obtain ⟨δ, hδ, hconf⟩ := V5_1.NativeCompactness.exists_whole_neck_tolerance h₀ h₁ p hη hsep
  filter_upwards [hWidth δ hδ] with n hn s t
  obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 (hOutput n) η hη)
  let a := min b s
  have ha : a ≤ s := min_le_right _ _
  have hstart (t : ChordInterval) : dist (U n (a, t)) p < η :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hb a (min_le_left _ _))
  exact (hconf (U n) a s (fun q _ ↦ hBoundary n q) hstart
    (fun q _ t ↦ hn q t) s (right_mem_Icc.2 ha) t).trans_le (min_le_left _ _)

end JainFirst.Floer
