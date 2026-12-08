module

public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Quantitative inverse fibre coordinates on the original compact
native feature family. The estimate concerns the actual ambient tube,
not just injectivity or a separately chosen coordinate chart. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {Z V W : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual inverse on the image of one positive fibre ball is
uniformly Lipschitz; the forward map is also uniformly Lipschitz.
The controlling constants precede the compact parameters. -/
theorem exists_compact_fiber_ambient_biLipschitz (F : Z × V → W) {K : Set Z}
    (hK : IsCompact K) (hF : ContDiff ℝ ∞ F)
    (hi : ∀ z ∈ K, Injective (fiberDerivative F (z, 0))) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ z ∈ K,
      ∀ v ∈ ball (0 : V) r, ∀ w ∈ ball (0 : V) r,
        ‖F (z,w) - F (z,v)‖ ≤ C * ‖w-v‖ ∧
        ‖w-v‖ ≤ C * ‖F (z,w) - F (z,v)‖ := by
  let A := fiberDerivative F
  have hA : Continuous A := by
    unfold A fiberDerivative
    exact (hF.continuous_fderiv (by simp)).clm_comp continuous_const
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
  have hUC := hS.uniformContinuousOn_of_continuous hA.continuousOn
  obtain ⟨κ, hκ, hsmall⟩ := Metric.uniformContinuousOn_iff.1 hUC ε hε
  let r : ℝ := min κ 1
  have hr : 0 < r := lt_min hκ one_pos
  have hd (z : Z) (hz : z ∈ K) (v : V) (hv : v ∈ ball (0 : V) r) :
      ‖A (z,v) - A (z,0)‖ ≤ ε := by
    have hm : ‖v‖ < r := by simpa only [mem_ball,dist_zero_right] using hv
    have hv₁ : v ∈ closedBall (0 : V) 1 :=
      mem_closedBall.2 (by rw [dist_zero_right]; exact (hm.trans_le (min_le_right _ _)).le)
    have hzero : (0 : V) ∈ closedBall 0 1 := mem_closedBall_self one_pos.le
    have hdist : dist (z,v) (z,(0 : V)) < κ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
      exact hm.trans_le (min_le_left _ _)
    exact (by simpa only [dist_eq_norm] using
      (hsmall (z,v) ⟨hz,hv₁⟩ (z,0) ⟨hz,hzero⟩ hdist).le)
  let C := max (B + ε) (2 * B)
  refine ⟨r,hr,C,(by positivity : 0 < 2 * B).trans_le (le_max_right _ _),?_⟩
  intro z hz v hv w hw
  let g (u : V) := F (z,u) - A (z,0) u
  have hg (u : V) : HasFDerivAt g (A (z,u) - A (z,0)) u :=
    (hasFDerivAt_fiberDerivative F (p := (z,u))
      (hF.differentiable (by simp) (z,u))).sub (A (z,0)).hasFDerivAt
  have hmv := (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ ↦ (hg u).differentiableAt)
    (fun u hu ↦ by rw [(hg u).fderiv]; exact hd z hz u hu) hv hw
  have hSum : F (z,w) - F (z,v) = A (z,0) (w-v) + (g w-g v) := by
    dsimp [g]
    rw [map_sub]
    abel
  have hDiff : A (z,0) (w-v) = (F (z,w)-F (z,v)) - (g w-g v) := by
    rw [hSum, add_sub_cancel_right]
  constructor
  · calc
      _ = ‖A (z,0) (w-v) + (g w-g v)‖ := congrArg norm hSum
      _ ≤ ‖A (z,0) (w-v)‖ + ‖g w-g v‖ := norm_add_le _ _
      _ ≤ B * ‖w-v‖ + ε * ‖w-v‖ := add_le_add (hnorm z hz (w-v)).1 hmv
      _ = (B+ε) * ‖w-v‖ := (add_mul _ _ _).symm
      _ ≤ C * ‖w-v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hNorm : ‖A (z,0) (w-v)‖ ≤ ‖F (z,w)-F (z,v)‖ + ε * ‖w-v‖ :=
      (congrArg norm hDiff).le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hmv))
    have hLower := (hnorm z hz (w-v)).2.trans (mul_le_mul_of_nonneg_left hNorm hB.le)
    rw [mul_add, ← mul_assoc, hBε] at hLower
    exact (show ‖w-v‖ ≤ (2*B) * ‖F (z,w)-F (z,v)‖ by linarith).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_compact_fiber_ambient_biLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_compact_fiber_ambient_biLipschitz

end JainFirst.Unconditional.DiscNonlinear
