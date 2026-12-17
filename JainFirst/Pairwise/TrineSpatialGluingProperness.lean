module

public import JainFirst.Floer.CompactStripShift
public import JainFirst.Native.StripOrbitNeighborhood

/-!
# Separation of two-level maps from the unbroken strip quotient

Two positive longitudinal oscillations whose centers separate with the
neck cannot remain close, after any translation, to one fixed compactified
map. Uniform continuity at the two ends gives an actual open neighborhood
of every native quotient point that excludes all such long-neck maps.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local notation "Square" => (ChordInterval × ChordInterval)

variable {M : Type} [MetricSpace M]

private theorem dist_values_le_twice_dist
    (f u : C(Square,M)) (p q : Square) :
    dist (f p) (f q) ≤ 2 * dist f u + dist (u p) (u q) := by
  calc
    dist (f p) (f q) ≤ dist (f p) (u p) + dist (u p) (f q) := dist_triangle _ _ _
    _ ≤ dist f u + (dist (u p) (u q) + dist (u q) (f q)) :=
      add_le_add (ContinuousMap.dist_apply_le_dist p) (dist_triangle _ _ _)
    _ ≤ dist f u + (dist (u p) (u q) + dist f u) := by
      have h : dist (u q) (f q) ≤ dist f u := by
        simpa only [dist_comm (u q) (f q)] using
          (ContinuousMap.dist_apply_le_dist (f := f) (g := u) q)
      exact add_le_add le_rfl (add_le_add le_rfl h)
    _ = 2 * dist f u + dist (u p) (u q) := by ring

/-- Two fixed positive oscillations, centered at the two diverging neck
positions, force uniform separation from every translate of one fixed
compactified map. The target map needs only its actual continuous ends. -/
theorem exists_long_neck_dist_compactStripShift_ge
    (u : C(Square,M)) (s₀ s₁ r₀ r₁ : ℝ) (t₀ t₁ : ChordInterval)
    {c : ℝ} (hc : 0 < c) :
    ∃ T : ℝ, ∀ ℓ ≥ T, ∀ f : C(Square,M),
      c < dist (f (stripParameter (s₀-ℓ),t₀)) (f (stripParameter (s₁-ℓ),t₀)) →
      c < dist (f (stripParameter (r₀+ℓ),t₁)) (f (stripParameter (r₁+ℓ),t₁)) →
      ∀ a : ℝ, c/4 ≤ dist (compactStripShift a f) u := by
  have hε : 0 < c/8 := div_pos hc (by norm_num)
  obtain ⟨b,hb⟩ := eventually_atBot.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atBot u) (c/8) hε)
  obtain ⟨d,hd⟩ := eventually_atTop.1
    (Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atTop u) (c/8) hε)
  refine ⟨max (max s₀ s₁-b) (d-min r₀ r₁), ?_⟩
  intro ℓ hℓ f hLeft hRight a
  by_contra! hClose
  have hL : max s₀ s₁-b ≤ ℓ := (le_max_left _ _).trans hℓ
  have hR : d-min r₀ r₁ ≤ ℓ := (le_max_right _ _).trans hℓ
  by_cases ha : 0 ≤ a
  · let p : Square := (stripParameter (s₀-ℓ-a),t₀)
    let q : Square := (stripParameter (s₁-ℓ-a),t₀)
    have hp : s₀-ℓ-a ≤ b := by linarith [le_max_left s₀ s₁]
    have hq : s₁-ℓ-a ≤ b := by linarith [le_max_right s₀ s₁]
    have hp' : dist (u p) (u (chordStart,t₀)) < c/8 := by
      simpa only [p,dist_comm] using hb _ hp t₀
    have hq' : dist (u (chordStart,t₀)) (u q) < c/8 := by
      simpa only [q] using hb _ hq t₀
    have hu : dist (u p) (u q) < c/4 := by
      have := dist_triangle (u p) (u (chordStart,t₀)) (u q)
      linarith
    have hpEval : compactStripShift a f p = f (stripParameter (s₀-ℓ),t₀) := by
      simp only [p,compactStripShift_finite,sub_add_cancel]
    have hqEval : compactStripShift a f q = f (stripParameter (s₁-ℓ),t₀) := by
      simp only [q,compactStripShift_finite,sub_add_cancel]
    have hBound := dist_values_le_twice_dist (compactStripShift a f) u p q
    rw [hpEval,hqEval] at hBound
    linarith
  · have ha' : a < 0 := lt_of_not_ge ha
    let p : Square := (stripParameter (r₀+ℓ-a),t₁)
    let q : Square := (stripParameter (r₁+ℓ-a),t₁)
    have hp : d ≤ r₀+ℓ-a := by linarith [min_le_left r₀ r₁]
    have hq : d ≤ r₁+ℓ-a := by linarith [min_le_right r₀ r₁]
    have hp' : dist (u p) (u (chordFinish,t₁)) < c/8 := by
      simpa only [p,dist_comm] using hd _ hp t₁
    have hq' : dist (u (chordFinish,t₁)) (u q) < c/8 := by
      simpa only [q] using hd _ hq t₁
    have hu : dist (u p) (u q) < c/4 := by
      have := dist_triangle (u p) (u (chordFinish,t₁)) (u q)
      linarith
    have hpEval : compactStripShift a f p = f (stripParameter (r₀+ℓ),t₁) := by
      simp only [p,compactStripShift_finite,sub_add_cancel]
    have hqEval : compactStripShift a f q = f (stripParameter (r₁+ℓ),t₁) := by
      simp only [q,compactStripShift_finite,sub_add_cancel]
    have hBound := dist_values_le_twice_dist (compactStripShift a f) u p q
    rw [hpEval,hqEval] at hBound
    linarith

end JainFirst.Floer
