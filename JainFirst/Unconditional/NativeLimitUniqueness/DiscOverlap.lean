module

public import JainFirst.StripBubble3Boundary
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Overlap forced by capture of the same original energy

A positive amount of the original energy cannot lie in a core which is
entirely outside another exhausting core. Applied to the two actual strip
boundary centres this identifies their side and bounds their relative
longitudinal positions at the sum of the two original disc scales.
-/

@[expose] public noncomputable section

open Complex Filter Metric Set Topology
open JainFirst.StripCompactness

namespace JainFirst.Unconditional.NativeLimitUniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Positive core capture and an exterior bound for the same mass force
the two closed core balls to meet in the metric sense. No independently
normalized energy or replacement source scale enters this argument. -/
theorem dist_le_of_core_capture {X : Type*} [PseudoMetricSpace X]
    (mass : Set X → ℝ) (c d : X) (r s η : ℝ)
    (hcore : η ≤ mass (closedBall c r))
    (hout : ∀ S : Set X, S ⊆ (closedBall d s)ᶜ → mass S < η) :
    dist c d ≤ r + s := by
  by_contra hdist
  have hsub : closedBall c r ⊆ (closedBall d s)ᶜ := by
    intro z hz hzd
    have hzc : dist z c ≤ r := mem_closedBall.1 hz
    have hzd' : dist z d ≤ s := mem_closedBall.1 hzd
    have htri := dist_triangle c z d
    rw [dist_comm c z] at htri
    exact hdist (htri.trans (add_le_add hzc hzd'))
  exact (not_lt_of_ge hcore) (hout _ hsub)

/-- The horizontal coordinate of the actual boundary centre is the
original node, for both insertion conventions. -/
theorem node_distance_le_boundaryCentre_distance
    (upper lower : Bool) (a b : ℝ) :
    |a - b| ≤ dist (boundaryAffine upper a 1 0) (boundaryAffine lower b 1 0) := by
  have h := Complex.abs_re_le_norm
    (boundaryAffine upper a 1 0 - boundaryAffine lower b 1 0)
  cases upper <;> cases lower <;>
    simpa [boundaryAffine, Complex.dist_eq] using h

/-- Centres on different original strip boundaries are at least one unit
apart, regardless of their longitudinal positions. -/
theorem one_le_boundaryCentre_distance_of_side_ne
    {upper lower : Bool} (hside : upper ≠ lower) (a b : ℝ) :
    1 ≤ dist (boundaryAffine upper a 1 0) (boundaryAffine lower b 1 0) := by
  have h := Complex.abs_im_le_norm
    (boundaryAffine upper a 1 0 - boundaryAffine lower b 1 0)
  cases upper <;> cases lower
  · exact (hside rfl).elim
  · simpa [boundaryAffine, Complex.dist_eq] using h
  · simpa [boundaryAffine, Complex.dist_eq] using h
  · exact (hside rfl).elim

/-- Overlap at vanishing original scales identifies the boundary side and
gives one bound at the sum of those same scales. -/
theorem side_and_node_bound_of_core_overlap
    (upper lower : Bool) (a b ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    {R S : ℝ} (hR : 0 < R) (_hS : 0 < S)
    (hoverlap : ∀ᶠ n in atTop,
      dist (boundaryAffine upper (a n) 1 0) (boundaryAffine lower (b n) 1 0) ≤
        ε n * R + δ n * S) :
    upper = lower ∧ ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      |b n - a n| ≤ C * (ε n + δ n) := by
  have hsmall : ∀ᶠ n in atTop, ε n * R + δ n * S < 1 := by
    have ht : Tendsto (fun n ↦ ε n * R + δ n * S) atTop (𝓝 0) := by
      simpa only [zero_mul, zero_add] using (hε₀.mul_const R).add (hδ₀.mul_const S)
    exact ht.eventually (gt_mem_nhds one_pos)
  have hside : upper = lower := by
    by_contra hne
    obtain ⟨n, hn, hn'⟩ := (hoverlap.and hsmall).exists
    have hone := one_le_boundaryCentre_distance_of_side_ne hne (a n) (b n)
    linarith
  refine ⟨hside, max R S, hR.trans_le (le_max_left R S), ?_⟩
  filter_upwards [hoverlap] with n hn
  have hdist := node_distance_le_boundaryCentre_distance upper lower (a n) (b n)
  rw [abs_sub_comm] at hdist
  have hR' : R ≤ max R S := le_max_left R S
  have hS' : S ≤ max R S := le_max_right R S
  have hbound : ε n * R + δ n * S ≤ max R S * (ε n + δ n) := by
    nlinarith [mul_le_mul_of_nonneg_left hR' (hε n).le,
      mul_le_mul_of_nonneg_left hS' (hδ n).le]
  exact hdist.trans (hn.trans hbound)

/-- The comparison at the actual native boundary centres, with one common
original mass function. Positivity and exterior exhaustion can be supplied
by the two retained native disc readings without reselecting either one. -/
theorem side_and_node_bound_of_captured_mass
    (mass : ℕ → Set ℂ → ℝ) (upper lower : Bool) (a b ε δ : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (η : ℝ)
    (hcore : ∀ᶠ n in atTop,
      η ≤ mass n (closedBall (boundaryAffine upper (a n) 1 0) (ε n * R)))
    (hout : ∀ᶠ n in atTop, ∀ T : Set ℂ,
      T ⊆ (closedBall (boundaryAffine lower (b n) 1 0) (δ n * S))ᶜ →
        mass n T < η) :
    upper = lower ∧ ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      |b n - a n| ≤ C * (ε n + δ n) := by
  apply side_and_node_bound_of_core_overlap upper lower a b ε δ hε hδ hε₀ hδ₀ hR hS
  filter_upwards [hcore, hout] with n hc ho
  exact dist_le_of_core_capture (mass n) _ _ _ _ η hc ho

end JainFirst.Unconditional.NativeLimitUniqueness
