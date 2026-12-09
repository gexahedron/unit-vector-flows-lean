module

public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# A common fibre radius for an actual compact family

Uniform continuity of the vertical derivative near the compact set of
centres gives a common ball of injectivity. The same argument gives
uniform upper and lower derivative estimates on that ball.
-/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {Z V W : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual derivative of the vertical variable in a smooth family. -/
def fiberDerivative (F : Z × V → W) (p : Z × V) : V →L[ℝ] W :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Z V)

omit [FiniteDimensional ℝ V] in
theorem hasFDerivAt_fiberDerivative (F : Z × V → W) {p : Z × V}
    (hF : DifferentiableAt ℝ F p) :
    HasFDerivAt (fun v : V ↦ F (p.1, v)) (fiberDerivative F p) p.2 := by
  have h : HasFDerivAt (fun v : V ↦ (p.1, v)) (ContinuousLinearMap.inr ℝ Z V) p.2 := by
    convert (ContinuousLinearMap.inr ℝ Z V).hasFDerivAt.const_add (p.1, (0 : V)) using 1
    funext v
    simp
  exact hF.hasFDerivAt.comp p.2 h

/-- An everywhere smooth family with injective derivatives at the compact
set of centres has one radius of fibre injectivity and one constant
controlling all actual vertical derivatives in this radius. -/
theorem exists_compact_fiberDerivative_radius (F : Z × V → W) {K : Set Z}
    (hK : IsCompact K) (hF : ContDiff ℝ ∞ F)
    (hi : ∀ z ∈ K, Injective (fiberDerivative F (z, 0))) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ z ∈ K,
      InjOn (fun v : V ↦ F (z, v)) (ball 0 r) ∧
      ∀ v ∈ ball (0 : V) r, ∀ w : V,
        ‖fiberDerivative F (z, v) w‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖fiberDerivative F (z, v) w‖ := by
  let A := fiberDerivative F
  have hA : Continuous A := (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  let A₀ (z : Z) : V →L[ℝ] W := A (z, 0)
  have hA₀ : ContinuousOn A₀ K := (hA.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨B, hB, hnorm⟩ := exists_norm_bounds_of_compact_injective_family hK A₀ hA₀ hi
  let ε : ℝ := (2 * B)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hBε : B * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp
  let S : Set (Z × V) := K ×ˢ closedBall 0 1
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hu := hS.uniformContinuousOn_of_continuous hA.continuousOn
  obtain ⟨κ, hκ, hsmall⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  let r : ℝ := min κ 1
  have hr : 0 < r := lt_min hκ one_pos
  have hd (z : Z) (hz : z ∈ K) (v : V) (hv : v ∈ ball (0 : V) r) :
      ‖A (z, v) - A (z, 0)‖ ≤ ε := by
    have hm : ‖v‖ < r := by simpa only [mem_ball, dist_zero_right] using hv
    have hv₁ : v ∈ closedBall (0 : V) 1 :=
      mem_closedBall.2 (by rw [dist_zero_right]; exact (hm.trans_le (min_le_right _ _)).le)
    have hzero : (0 : V) ∈ closedBall 0 1 := mem_closedBall_self one_pos.le
    have hdist : dist (z, v) (z, (0 : V)) < κ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact hm.trans_le (min_le_left _ _)
    exact (by simpa only [dist_eq_norm] using
      (hsmall (z, v) ⟨hz, hv₁⟩ (z, 0) ⟨hz, hzero⟩ hdist).le)
  let C := max (B + ε) (2 * B)
  have hC : 0 < C := (by positivity : 0 < 2 * B).trans_le (le_max_right _ _)
  refine ⟨r, hr, C, hC, fun z hz ↦ ⟨?_, ?_⟩⟩
  · intro v hv w hw he
    change F (z, v) = F (z, w) at he
    let g (v : V) := F (z, v) - A (z, 0) v
    have hg (v : V) : HasFDerivAt g (A (z, v) - A (z, 0)) v :=
      (hasFDerivAt_fiberDerivative F (p := (z, v))
        (hF.differentiable (by simp) (z, v))).sub (A (z, 0)).hasFDerivAt
    have hmv := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ ↦ (hg v).differentiableAt)
      (fun v hv ↦ by rw [(hg v).fderiv]; exact hd z hz v hv) hv hw
    have hg' : g w - g v = -(A (z, 0) (w - v)) := by
      dsimp only [g]
      rw [he, map_sub]
      abel
    rw [hg', norm_neg] at hmv
    have h := (hnorm z hz (w - v)).2.trans (mul_le_mul_of_nonneg_left hmv hB.le)
    rw [← mul_assoc, hBε] at h
    have hz : ‖w - v‖ = 0 := by linarith [norm_nonneg (w - v)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro v hv w
    have hvd : ‖(A (z, v) - A (z, 0)) w‖ ≤ ε * ‖w‖ :=
      ((A (z, v) - A (z, 0)).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (hd z hz v hv) (norm_nonneg w))
    have h₀ : ‖A (z, v) w‖ ≤ ‖A (z, 0) w‖ + ε * ‖w‖ := by
      calc
        _ = ‖A (z, 0) w + (A (z, v) - A (z, 0)) w‖ := by
          congr 1
          rw [sub_apply]
          abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hvd)
    have h₁ : ‖A (z, 0) w‖ ≤ ‖A (z, v) w‖ + ε * ‖w‖ := by
      calc
        _ = ‖A (z, v) w - (A (z, v) - A (z, 0)) w‖ := by
          rw [sub_apply, sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hvd)
    refine ⟨?_, ?_⟩
    · calc
        _ ≤ B * ‖w‖ + ε * ‖w‖ := h₀.trans (add_le_add (hnorm z hz w).1 le_rfl)
        _ = (B + ε) * ‖w‖ := (add_mul _ _ _).symm
        _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)
    · have hl := (hnorm z hz w).2.trans (mul_le_mul_of_nonneg_left h₁ hB.le)
      rw [mul_add, ← mul_assoc, hBε] at hl
      exact (show ‖w‖ ≤ (2 * B) * ‖A (z, v) w‖ by linarith).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end JainFirst.Floer.V4
