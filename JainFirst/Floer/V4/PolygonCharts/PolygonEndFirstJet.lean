module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawFirstJet
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowTails
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Physical first jets and one common cutoff for the original polygon ends. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section PhysicalJet

variable {E H M O V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hform : form.IsNondegenerate)
  {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- Interior smoothness is inherited from the actual polygon on each original end. -/
theorem eventually_contMDiffAt_polygonEnd :
    ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      ContMDiffAt P I ∞ (u.toFun ∘ e) (s, t) := by
  have hs : ContMDiffOn P I ∞ (u.toFun ∘ e) (endHalfStrip (decide (i = 0))) :=
    u.smooth.comp ((D.polygonData n X d).endChart i).smooth.contMDiffOn
      ((D.polygonData n X d).endChart i).mapsTo_surface
  have hfirst : ∀ᶠ s : ℝ in endFilter (decide (i = 0)),
      if i = 0 then s < 0 else 0 < s := by
    by_cases hi : i = 0
    · simpa [endFilter, hi] using (eventually_lt_atBot (0 : ℝ))
    · simpa [endFilter, hi] using (eventually_gt_atTop (0 : ℝ))
  filter_upwards [hfirst] with s hsign t ht
  apply hs.contMDiffAt
  apply mem_interior_iff_mem_nhds.mp
  exact (mem_interior_endHalfStrip_iff _ _).2 ⟨by simpa using hsign, ht⟩

include hform in
/-- The bounded first jet in a true end chart is transported to the original
polygon and any smooth ambient target coordinates. -/
theorem exists_polygonEnd_targetFirstJet_bound
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {L₀ L₁ : Set M} (g : HamiltonianChord B L₀ L₁) (hg : ends i = g.val)
    (hx : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0)
    {r : M → W} (hr : ContMDiff I 𝓘(ℝ, W) ∞ r)
    {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ s : ℝ in endFilter (decide (i = 0)),
      ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖fderiv ℝ (r ∘ u.toFun ∘ e) (s, t)‖ ≤ A :=
  exists_chordFlowRawEnd_targetFirstJet_bound B hform ψ hx hzero hr
    (eventually_contMDiffAt_polygonEnd D X d u i)
    (polygonEndFlow_tendsto D hform X d u i g hg) hC hjet

end PhysicalJet

/-- Finitely many actual end bounds admit one nonnegative length cutoff.
The cutoff changes neither an end chart nor any chosen data. -/
theorem exists_common_polygonEnd_cutoff {n : ℕ}
    (p : Fin (n + 1) → ℝ → ℝ → Prop)
    (hp : ∀ i, ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1, p i s t) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i s, (if i = 0 then s < -R else R < s) →
      ∀ t ∈ Ioo (0 : ℝ) 1, p i s t := by
  have hb (i : Fin (n + 1)) : ∃ r : ℝ, 0 ≤ r ∧ ∀ s,
      (if i = 0 then s < -r else r < s) → ∀ t ∈ Ioo (0 : ℝ) 1, p i s t := by
    by_cases hi : i = 0
    · have h := hp i
      rw [show endFilter (decide (i = 0)) = atBot by simp [endFilter, hi]] at h
      obtain ⟨a, ha⟩ := eventually_atBot.1 h
      refine ⟨max 0 (-a), le_max_left _ _, fun s hs ↦ ha s ?_⟩
      rw [ite_eq_left hi] at hs
      linarith [le_max_right (0 : ℝ) (-a)]
    · have h := hp i
      rw [show endFilter (decide (i = 0)) = atTop by simp [endFilter, hi]] at h
      obtain ⟨a, ha⟩ := eventually_atTop.1 h
      refine ⟨max 0 a, le_max_left _ _, fun s hs ↦ ha s ?_⟩
      rw [ite_eq_right hi] at hs
      exact (le_max_right _ _).trans hs.le
  choose r hr hbound using hb
  refine ⟨∑ i, r i, Finset.sum_nonneg (fun i _ ↦ hr i), ?_⟩
  intro i s hs
  have hri : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  apply hbound i s
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at hs ⊢
    linarith
  · rw [ite_eq_right hi] at hs ⊢
    exact hri.trans_lt hs

end JainFirst.Floer.V4
