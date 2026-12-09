module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AnnularGradient
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.HalfAnnulus

/-! Scale-correct gradients make the actual original half-annulus shells
small in their target metric; there is no replacement map at the collar. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness HalfAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

theorem discAnnularShellSmall_of_gradient
    (u : ℕ → Strip D input output) {e : M → W} (he : Isometry e)
    (he' : ContMDiff I 𝓘(ℝ,W) 1 e) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hGrad : ∀ κ > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ z ∈ complexStrip,
      2 * ε n * R ≤ dist z (boundaryAffine upper s 1 0) →
      dist z (boundaryAffine upper s 1 0) ≤ b →
      dist z (boundaryAffine upper s 1 0) *
        ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ < κ) :
    ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ r ∈ Icc (2 * ε n * R) b,
      ∀ x ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * ε n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ∀ y ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * ε n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖y‖ → ‖y‖ ≤ r →
        dist ((u n).complexMap (boundaryAffine upper s 1 x))
          ((u n).complexMap (boundaryAffine upper s 1 y)) < η := by
  intro η hη
  let κ := η / (4 * (Real.pi + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨b,hb,hbHalf,R,hR,hSmall⟩ := hGrad κ hκ
  refine ⟨b,hb,hbHalf,R,hR,hSmall.mono fun n hn r hr x hx hxr hxr' y hy hyr hyr' ↦ ?_⟩
  let a := max (2 * ε n * R) (r / 2)
  have ha₀ : 0 < 2 * ε n * R := by have h := hε n; positivity
  have ha : 0 < a := ha₀.trans_le (le_max_left _ _)
  have har : r ≤ 2 * a := by
    have h := le_max_right (2 * ε n * R) (r / 2)
    change r / 2 ≤ a at h
    linarith
  let f := e ∘ (u n).complexMap ∘ boundaryAffine upper s 1
  have hread (z : ℂ) (hz : 0 ≤ z.im) (hzr : ‖z‖ ≤ r) :=
    boundaryAffine_unit_readout_derivative (u n) he' upper s hz
      (show ‖z‖ < 1 by linarith only [hzr,hr.2,hbHalf])
  have hder (z : ℂ) (hz : 0 ≤ z.im) (hza : a ≤ ‖z‖) (hzr : ‖z‖ ≤ r) :
      ‖z‖ * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ κ := by
    have hmap : boundaryAffine upper s 1 z ∈ complexStrip :=
      boundaryAffine_mem_strip upper s (ε := 1) (R := r) zero_le_one
        (by rw [one_mul]; linarith only [hr.2,hbHalf])
        ⟨hz,mem_closedBall_zero_iff.2 hzr⟩
    have hd : dist (boundaryAffine upper s 1 z) (boundaryAffine upper s 1 0) = ‖z‖ := by
      rw [boundaryAffine_dist_same_node,abs_one,one_mul]
    have hmin : 2 * ε n * R ≤ ‖z‖ := (le_max_left _ _).trans hza
    have h := hn _ hmap (by rw [hd]; exact hmin) (by rw [hd]; exact hzr.trans hr.2)
    change ‖z‖ * ‖fderivWithin ℝ (e ∘ (u n).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane z‖ ≤ κ
    rw [(hread z hz hzr).2]
    simpa only [hd] using h.le
  have h := halfAnnulus_norm_sub_le_of_scaled_derivative ha hκ.le har
    (fun z hz _ hzr ↦ (hread z hz hzr).1) hder
    (show 0 ≤ x.im ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ r from ⟨hx.1,max_le hx.2.1 hxr,hxr'⟩)
    (show 0 ≤ y.im ∧ a ≤ ‖y‖ ∧ ‖y‖ ≤ r from ⟨hy.1,max_le hy.2.1 hyr,hyr'⟩)
  have hsmall : 2 * (Real.pi + 1) * κ < η := by
    have heq : 2 * (Real.pi + 1) * κ = η / 2 := by dsimp [κ]; field_simp; ring
    rw [heq]
    exact half_lt_self hη
  rw [← he.dist_eq, dist_eq_norm]
  exact h.trans_lt hsmall

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularShellSmall_of_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discAnnularShellSmall_of_gradient
