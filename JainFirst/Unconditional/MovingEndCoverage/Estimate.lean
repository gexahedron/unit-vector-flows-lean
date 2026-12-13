module

public import JainFirst.Unconditional.MovingEndCoverage.Factor
import all JainFirst.StripGluingQuasilinear

/-! One difference estimate on values and localized jets. It controls the
Newton step in the Sobolev norm and the converse step in uniform distance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.StripGluing.Nonlinear JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {X J V Y α : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (F : X → Lp Y p μ) (L : X →L[ℝ] Lp J p μ)
  (w : α → X →L[ℝ] V) (G : α → V → J →L[ℝ] Y)


structure Control (r C K : ℝ) : Prop where
  diff : DifferentiableAt ℝ F 0
  jet : ‖L‖ ≤ C
  value : ∀ z, ‖w z‖ ≤ C
  lip : ∀ᵐ z ∂μ, ∀ u ∈ ball (0 : V) r, ∀ v ∈ ball (0 : V) r,
    ‖G z u - G z v‖ ≤ K * ‖u - v‖
  read : ∀ x, (∀ z, ‖w z x‖ < r) → Factors F L w G x

variable {F L w G} {r C K : ℝ}

theorem Control.bound (H : Control F L w G r C K) (z : α) (x : X) :
    ‖w z x‖ ≤ C * ‖x‖ := (w z).le_of_opNorm_le (H.value z) x

theorem Control.deriv (H : Control F L w G r C K) (hr : 0 < r) (k : X) :
    ∀ᵐ z ∂μ, fderiv ℝ F 0 k z = G z 0 (L k z) := by
  apply derivative_factor F L w G H.diff
  · filter_upwards [H.lip] with z hz
    refine Metric.continuousAt_iff'.2 ?_
    intro ε hε
    have ht : Tendsto (fun u : V ↦ K * ‖u - 0‖) (𝓝 0) (𝓝 0) := by
      simpa only [sub_zero,id_eq,norm_zero,mul_zero] using!
        (tendsto_id : Tendsto (fun u : V ↦ u) (𝓝 0) (𝓝 0)).norm.const_mul K
    filter_upwards [ball_mem_nhds (0 : V) hr,ht.eventually (gt_mem_nhds hε)] with u hu hb
    rw [dist_eq_norm]
    exact (hz _ hu 0 (mem_ball_self hr)).trans_lt hb
  have ht : Tendsto (fun x : X ↦ C * ‖x‖) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,norm_zero,mul_zero] using!
      (tendsto_id : Tendsto (fun u : X ↦ u) (𝓝 0) (𝓝 0)).norm.const_mul C
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with x hx
  exact H.read x fun z ↦ (H.bound z x).trans_lt hx

theorem Control.difference (H : Control F L w G r C K)
    (hr : 0 < r) (hK : 0 ≤ K) {x y : X} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hsr : s < r) (hx : ∀ z, ‖w z x‖ ≤ s) (hy : ∀ z, ‖w z y‖ < r)
    (hxy : ∀ z, ‖w z (x-y)‖ ≤ t) :
    ‖remainder F (fderiv ℝ F 0) x - remainder F (fderiv ℝ F 0) y‖ ≤
      K * C * (s * ‖x - y‖ + t * ‖y‖) := by
  let D := fderiv ℝ F 0
  let a := F x - F y - D (x-y)
  have he : remainder F D x - remainder F D y = a := by
    unfold remainder a
    rw [map_sub]
    abel
  rw [he]
  have hae : ∀ᵐ z ∂μ, ‖a z‖ ≤ (K*s)*‖L (x-y) z‖ + (K*t)*‖L y z‖ + 0*‖L y z‖ := by
    filter_upwards [H.read x (fun z ↦ (hx z).trans_lt hsr),H.read y hy,
      H.deriv hr (x-y),H.lip,Lp.coeFn_sub (F x - F y) (D (x-y)),Lp.coeFn_sub (F x) (F y),
      Lp.coeFn_sub (L x) (L y)] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have hj : L (x-y) z = L x z - L y z := by rw [map_sub,h₇,Pi.sub_apply]
    have ha : a z =
        (G z (w z x) - G z 0) (L (x-y) z) + (G z (w z x) - G z (w z y)) (L y z) := by
      unfold a
      rw [h₅,Pi.sub_apply,h₆,Pi.sub_apply,show D (x-y) z = _ from h₃,
        show F x z = _ from (sub_eq_iff_eq_add.mp h₁),
        show F y z = _ from (sub_eq_iff_eq_add.mp h₂),hj]
      simp only [sub_apply,map_sub]
      abel
    have hb := h₄ _ (mem_ball_zero_iff.mpr ((hx z).trans_lt hsr))
    have hh := hb 0 (mem_ball_self hr)
    rw [sub_zero] at hh
    have hl := hb _ (mem_ball_zero_iff.mpr (hy z))
    rw [← map_sub] at hl
    rw [ha,zero_mul,add_zero]
    exact (norm_add_le _ _).trans (add_le_add
      ((G z (w z x) - G z 0).le_of_opNorm_le
        (hh.trans (mul_le_mul_of_nonneg_left (hx z) hK)) _)
      ((G z (w z x) - G z (w z y)).le_of_opNorm_le
        (hl.trans (mul_le_mul_of_nonneg_left (hxy z) hK)) _))
  have h := norm_le_three_of_ae_norm_le (f := a) (g := L (x-y)) (h := L y) (k := L y)
    (a := K*s) (b := K*t) (c := 0) (by positivity) (by positivity) le_rfl hae
  rw [zero_mul,add_zero] at h
  exact h.trans ((add_le_add
    (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le H.jet (x-y)) (by positivity))
    (mul_le_mul_of_nonneg_left (L.le_of_opNorm_le H.jet y) (by positivity))).trans_eq (by ring))

end JainFirst.Unconditional.MovingEndCoverage
