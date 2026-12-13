module

public import JainFirst.Unconditional.MovingEndCoverage.Estimate
public import JainFirst.Unconditional.MovingEndInverse.Weighted
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton

/-! Uniform radii for the correction on a phase slice. The solution and
its uniqueness refer to the joint state, including the displacement of the
original member parameter. -/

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


open ContinuationBreakingValueUniqueness ContinuationCoherentCorrections
  MovingEndInverse JainFirst.Native.StripAnalysis

theorem Control.quadratic {F : X → Lp Y p μ} {L : X →L[ℝ] Lp J p μ}
    {w : α → X →L[ℝ] V} {G : α → V → J →L[ℝ] Y}
    {r C K ρ : ℝ} (H : Control F L w G r C K) (hr : 0 < r)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hρ : C * ρ < r)
    (x : X) (hx : x ∈ closedBall (0 : X) ρ) (y : X) (hy : y ∈ closedBall (0 : X) ρ) :
    ‖remainder F (fderiv ℝ F 0) x - remainder F (fderiv ℝ F 0) y‖ ≤
      K * C ^ 2 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hh {q : X} (hq : q ∈ closedBall 0 ρ) : C * ‖q‖ < r :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hq) hC) hρ
  exact (H.difference hr hK (mul_nonneg hC (norm_nonneg x))
    (mul_nonneg hC (norm_nonneg (x-y))) (hh hx) (fun z ↦ H.bound z x)
    (fun z ↦ (H.bound z y).trans_lt (hh hy)) (fun z ↦ H.bound z (x-y))).trans_eq (by ring)

def JointCorrection (F : X × ℝ → Lp Y p μ) (phase : X →L[ℝ] ℝ)
    (w : α → X × ℝ →L[ℝ] V) (M ρ η : ℝ) (x : X × ℝ) : Prop :=
  phase x.1 = 0 ∧ F x = 0 ∧ ‖x‖ ≤ 2 * M * ‖F 0‖ ∧ ‖x‖ ≤ ρ ∧
  ∀ y : X × ℝ, phase y.1 = 0 → F y = 0 →
    (‖y‖ ≤ ρ ∨ ∀ z, ‖w z y‖ ≤ η) → y = x

theorem joint_zero {r C K M : ℝ}
    (hr : 0 < r) (hC : 0 < C) (hK : 0 ≤ K) (hM : 0 < M) :
    ∃ ρ > (0 : ℝ), C * ρ < r ∧ ∃ η > (0 : ℝ), η < r ∧
      ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
        (F : X × ℝ → Lp Y p μ) (L : X × ℝ →L[ℝ] Lp J p μ)
        (w : α → X × ℝ →L[ℝ] V) (G : α → V → J →L[ℝ] Y),
        Control F L w G r C K →
        ∀ phase : X →L[ℝ] ℝ, HasPhysicalJointInverse phase (fderiv ℝ F 0) M →
          2 * M * ‖F 0‖ ≤ ρ → ∃ x, JointCorrection F phase w M ρ η x := by
  obtain ⟨ρ,hρ,hρ',hsmall⟩ :=
    exists_newton_radius (div_pos hr hC) hM.le (show 0 ≤ K*C^2 by positivity)
  have hc := (lt_div_iff₀' hC).mp hρ'
  obtain ⟨η,hη,hη',hsm⟩ := exists_newton_radius hr hM.le (show 0 ≤ K*C by positivity)
  refine ⟨ρ,hρ,hc,η,hη,hη',?_⟩
  rintro X _ _ _ f l v g H phase ⟨e,he,hb⟩ h₀
  let D := fderiv ℝ f 0
  let Q := (sliceInclusion phase).comp e.symm.toContinuousLinearMap
  have hD : D.comp Q = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change (D.comp (sliceInclusion phase)) (e.symm y) = y
    rw [show D.comp (sliceInclusion phase) = e.toContinuousLinearMap from he.symm]
    exact e.apply_symm_apply _
  have hQ : ‖Q‖ ≤ M := by
    refine Q.opNorm_le_bound hM.le fun y ↦ ?_
    exact e.symm.toContinuousLinearMap.le_of_opNorm_le hb y
  have hmem (y : X × ℝ) (hy : phase y.1 = 0) : y ∈ Q.range := by
    let u : phase.ker × ℝ := (⟨y.1,hy⟩,y.2)
    refine ⟨e u,?_⟩
    change sliceInclusion phase (e.symm (e u)) = y
    rw [e.symm_apply_apply]
    rfl
  obtain ⟨x,hx,hx',hz,hn,hu,_⟩ := exists_unique_zero_in_slice f D Q hM.le
    (by positivity : 0 ≤ K*C^2) hρ.le hD hQ (H.quadratic hr hC.le hK hc) hsmall (by linarith)
  have hpx : phase x.1 = 0 := by
    obtain ⟨u,rfl⟩ := hx'
    exact (e.symm u).1.property
  refine ⟨x,hpx,hz,hn,mem_closedBall_zero_iff.mp hx,?_⟩
  intro y hy hz' hs
  refine hu y (mem_closedBall_zero_iff.mpr ?_) (hmem y hy) hz'
  rcases hs with hs | hs
  · exact hs
  have hd := H.difference (x := y) (y := 0) hr hK hη.le hη.le hη' hs
    (fun z ↦ by simpa only [map_zero,norm_zero] using hr)
    (fun z ↦ by simpa only [sub_zero] using hs z)
  have hrem : ‖remainder f D y‖ ≤ K*C*η*‖y‖ := by
    simpa only [D,remainder,map_zero,sub_self,sub_zero,norm_zero,mul_zero,add_zero,
      mul_assoc] using hd
  have hnorm := norm_le_two_inverse_centre_of_value_remainder f D Q hD hM.le hQ
    (hmem y hy) hz' hrem (by nlinarith [mul_nonneg (show 0 ≤ M*(K*C) by positivity) hη.le])
  apply hnorm.trans
  rw [mul_assoc] at h₀
  exact (mul_le_mul_of_nonneg_left (Q.le_of_opNorm_le hQ _) zero_le_two).trans h₀

end JainFirst.Unconditional.MovingEndCoverage
