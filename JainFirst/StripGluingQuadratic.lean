module

public import JainFirst.StripGluingQuasilinear
public import JainFirst.StripGluingNewton
import all JainFirst.StripGluingQuasilinear

/-!
# Uniform quadratic estimates from nonlinear coefficients

Uniformly Lipschitz first derivatives of the coefficients give the quadratic difference
estimate in the completed jet norm. The resulting constant depends on the representative
map, the time derivative bound for the base map and the ball radius. In particular it
does not depend on the base map's value or the position of a neck.

The coefficient assumptions remain explicit. Constructing geometric boundary charts with
these bounds uniformly in the gluing parameter is not a consequence of this estimate.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace JainFirst.StripGluing.Nonlinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem taylor_difference_le {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : V → W} {f' : V → V →L[ℝ] W} {M : ℝ≥0}
    (hf : ∀ y, HasFDerivAt f (f' y) y) (hL : LipschitzWith M f') (w x y : V) :
    ‖f (w + x) - f (w + y) - f' w (x - y)‖ ≤
      M * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let g := fun v ↦ f (w + v)
  have hg (v : V) : HasFDerivAt g (f' (w + v)) v := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, g] using
      (hf (w + v)).comp v ((hasFDerivAt_id v).const_add w)
  have hderiv (v : V) : ‖fderiv ℝ g v - f' w‖ ≤ M * ‖v‖ := by
    rw [(hg v).fderiv]
    simpa only [add_sub_cancel_left] using hL.norm_sub_le (w + v) w
  have hq := quadratic_estimate_of_derivative_bound M.coe_nonneg
    (fun v (_ : v ∈ closedBall (0 : V) (‖x‖ + ‖y‖)) ↦ (hg v).differentiableAt)
    (fun v _ ↦ hderiv v)
    (x := x) (y := y)
    (by simpa only [mem_closedBall, dist_zero_right] using
      le_add_of_nonneg_right (norm_nonneg y))
    (by simpa only [mem_closedBall, dist_zero_right] using
      le_add_of_nonneg_left (norm_nonneg x))
  have heq : remainder g (f' w) x - remainder g (f' w) y =
      f (w + x) - f (w + y) - f' w (x - y) := by
    simp only [remainder, g, map_sub]
    abel
  rwa [heq] at hq

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
  {A' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
  {w b : ℝ × ℝ → V} {B C r : ℝ} {K L M : ℝ≥0}

/-- A uniform quadratic estimate for the actual `Lᵖ` quasilinear section. `A'` and `G'`
are its coefficient derivatives, with common Lipschitz bound `M`. All norms are those of
the completed jet space and actual equation `Lᵖ` space. -/
theorem quadratic_estimate_quasilinearSection
    (he : ∀ x : X, ∀ᵐ z ∂μ, (x.1 z).1 = e x z)
    (hAc : Continuous (uncurry A)) (hGc : Continuous (uncurry G))
    (hA'c : Continuous (uncurry A')) (hG'c : Continuous (uncurry G'))
    (hw : AEStronglyMeasurable w μ) (hb : AEStronglyMeasurable b μ)
    (hbB : ∀ z, ‖b z‖ ≤ B) (hAC : ∀ z y, ‖A z y‖ ≤ C)
    (hA : ∀ z y, HasFDerivAt (A z) (A' z y) y) (hA'K : ∀ z y, ‖A' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (G z) (G' z y) y) (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hA'L : ∀ z, LipschitzWith M (A' z)) (hG'L : ∀ z, LipschitzWith M (G' z))
    {x y : X} (hx : x ∈ closedBall (0 : X) r) (hy : y ∈ closedBall (0 : X) r) :
    ‖remainder (quasilinearSection e A G w b)
          (quasilinearLinearization e A A' G' w b 0) x -
        remainder (quasilinearSection e A G w b)
          (quasilinearLinearization e A A' G' w b 0) y‖ ≤
      (K * ‖e‖ + M * ‖e‖ * (B + 1 + ‖e‖ * r)) * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbB 0)
  have hAL (z : ℝ × ℝ) : LipschitzWith K (A z) := lipschitzOnWith_univ.mp
    (convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun v _ ↦ (hA z v).hasFDerivWithinAt)
      fun v _ ↦ NNReal.coe_le_coe.mp (hA'K z v))
  have hGL (z : ℝ × ℝ) : LipschitzWith L (G z) := lipschitzOnWith_univ.mp
    (convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun v _ ↦ (hG z v).hasFDerivWithinAt)
      fun v _ ↦ NNReal.coe_le_coe.mp (hG'K z v))
  let ε : ℝ := M * ‖e‖ * (‖x‖ + ‖y‖)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hr : 0 ≤ r := (norm_nonneg x).trans (by simpa using hx)
  have hval (z : ℝ × ℝ) : ‖e x z‖ + ‖e y z‖ ≤ ‖e‖ * (‖x‖ + ‖y‖) := by
    calc
      _ ≤ ‖e‖ * ‖x‖ + ‖e‖ * ‖y‖ := add_le_add
        (((e x).norm_coe_le_norm z).trans (e.le_opNorm x))
        (((e y).norm_coe_le_norm z).trans (e.le_opNorm y))
      _ = _ := by ring
  have hmA (z : ℝ × ℝ) :
      ‖A z (w z + e x z) - A z (w z + e y z) -
        A' z (w z + e 0 z) (e x z - e y z)‖ ≤ ε * ‖e x z - e y z‖ := by
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]
    simpa only [ε, mul_assoc] using
      (taylor_difference_le (hA z) (hA'L z) (w z) (e x z) (e y z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hval z) M.coe_nonneg)
        (norm_nonneg _))
  have hmG (z : ℝ × ℝ) :
      ‖G z (w z + e x z) - G z (w z + e y z) -
        G' z (w z + e 0 z) (e x z - e y z)‖ ≤ ε * ‖e x z - e y z‖ := by
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, add_zero]
    simpa only [ε, mul_assoc] using
      (taylor_difference_le (hG z) (hG'L z) (w z) (e x z) (e y z)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hval z) M.coe_nonneg)
        (norm_nonneg _))
  have hq := norm_remainder_le he hAc hGc hA'c hG'c hw hb hbB hAC hAL hGL hA'K hG'K
    (x₀ := 0) hε hmA hmG
  simp only [sub_zero] at hq
  have hyn : ‖y‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hy
  have heq : remainder (quasilinearSection e A G w b)
          (quasilinearLinearization e A A' G' w b 0) x -
        remainder (quasilinearSection e A G w b)
          (quasilinearLinearization e A A' G' w b 0) y =
      quasilinearSection e A G w b x - quasilinearSection e A G w b y -
        quasilinearLinearization e A A' G' w b 0 (x - y) := by
    simp only [remainder, map_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖x - y‖ * (K * ‖e‖ * (‖x‖ + ‖y‖) + ε * (B + 1 + ‖e‖ * ‖y‖)) := hq
    _ ≤ ‖x - y‖ * (K * ‖e‖ * (‖x‖ + ‖y‖) + ε * (B + 1 + ‖e‖ * r)) := by
      gcongr
    _ = _ := by dsimp [ε]; ring

end JainFirst.StripGluing.Nonlinear
