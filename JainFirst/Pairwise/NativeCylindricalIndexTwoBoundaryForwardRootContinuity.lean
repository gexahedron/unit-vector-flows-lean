module

public import JainFirst.Unconditional.Gluing.StrongParametricNewton

/-! Continuity of the **existing** phase-corrected states in a common
local source gauge. Project the base state onto the moving phase slice
as a trial, then absorb its residual. No new solution selection and no
comparison of the right-inverse kernels at distinct neck lengths are
needed. -/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {X Y α : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace α]

/-- At one length the trial lies in the same actual phase slice as the
corrected zero. The uniform quadratic contraction therefore bounds
its distance to that already chosen zero by its own residual. -/
theorem norm_cylindrical_selectedZero_sub_trial_le
    (f : X → Y) (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (x y : X)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hx : x ∈ Q.range) (hy : y ∈ Q.range) (hZero : f x = 0)
    {B C : ℝ} (hB : 0 ≤ B) (hQ : ‖Q‖ ≤ B)
    (hRem : ‖remainder f D x - remainder f D y‖ ≤ C * ‖x-y‖)
    (hsmall : B*C ≤ 1/2) :
    ‖x-y‖ ≤ 2*B*‖f y‖ := by
  have hFix (w : X) (hw : w ∈ Q.range) : Q (D w) = w := by
    obtain ⟨v,rfl⟩ := hw
    have hh := DFunLike.congr_fun hDQ v
    change D (Q v) = v at hh
    change Q (D (Q v)) = Q v
    exact congrArg (fun u : Y ↦ Q u) hh
  have hLin : D (x-y) = -f y - (remainder f D x - remainder f D y) := by
    simp only [map_sub,remainder,hZero]
    abel
  have hInv : x-y = Q (-f y - (remainder f D x - remainder f D y)) := by
    rw [← hLin]
    calc
      x-y = Q (D x)-Q (D y) :=
        congrArg₂ (fun a b : X ↦ a-b) (hFix x hx).symm (hFix y hy).symm
      _ = Q (D (x-y)) := by simp only [map_sub]
  have hAbsorb : ‖x-y‖ ≤ B * ‖f y‖ + (1/2) * ‖x-y‖ := by
    calc
      ‖x-y‖ ≤ B * (‖f y‖ + C * ‖x-y‖) := by
        calc
          ‖x-y‖ = ‖Q (-f y - (remainder f D x-remainder f D y))‖ := congrArg norm hInv
          _ ≤ B*‖-f y - (remainder f D x-remainder f D y)‖ := (Q.le_of_opNorm_le hQ) _
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ hB
            exact (norm_sub_le _ _).trans (add_le_add (norm_neg _).le hRem)
      _ ≤ B * ‖f y‖ + (1/2) * ‖x-y‖ := by
        rw [mul_add,← mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  linarith only [hAbsorb]

/-- The selected correction is continuous at the fixed reference
length if the original quadratic bounds persist after source gauge
transport. The comparison only uses a trial projected into the
correct phase slice, and a joint equation restricted to one original
local displacement ball. -/
theorem continuousAt_cylindrical_selectedPhaseZero
    (f : α → X → Y) (D : α → X →L[ℝ] Y) (Q : α → Y →L[ℝ] X)
    (x : α → X) (q : α) {B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ Y)
    (hQ : ∀ p, ‖Q p‖ ≤ B) (hQc : ∀ v, Continuous (fun p ↦ Q p v))
    (hDc : ContinuousAt (fun p ↦ D p (x q)) q)
    (hPhase : ∀ p, x p ∈ (Q p).range) (hZero : ∀ p, f p (x p) = 0)
    (hBall : ∀ᶠ p in 𝓝 q, x p ∈ closedBall (0 : X) r)
    (hq : x q ∈ ball (0 : X) r)
    (hQuad : ∀ p, ∀ u ∈ closedBall (0 : X) r, ∀ v ∈ closedBall (0 : X) r,
      ‖remainder (f p) (D p) u - remainder (f p) (D p) v‖ ≤
        C * (‖u‖+‖v‖) * ‖u-v‖)
    (hSmall : 4*B*C*r ≤ 1)
    (hF : ContinuousOn (fun p : α × X ↦ f p.1 p.2) (univ ×ˢ ball (0 : X) r)) :
    ContinuousAt x q := by
  let y (p : α) := Q p (D p (x q))
  have hy : ContinuousAt y q := by
    -- Strong continuity with a uniform norm bound evaluates a continuously
    -- varying vector at the reference length.
    have h₁ : Tendsto (fun p ↦ B*‖D p (x q)-D q (x q)‖) (𝓝 q) (𝓝 0) := by
      have hh := hDc
      rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero] at hh
      simpa only [mul_zero] using hh.const_mul B
    have h₂ : Tendsto (fun p ↦ ‖Q p (D q (x q))-Q q (D q (x q))‖) (𝓝 q) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 ((hQc (D q (x q))).tendsto q)
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (by simpa only [add_zero] using h₁.add h₂)
    have hSplit : y p-y q = Q p (D p (x q)-D q (x q)) +
        (Q p (D q (x q))-Q q (D q (x q))) := by
      simp only [y,map_sub]
      abel
    rw [hSplit]
    exact (norm_add_le _ _).trans (add_le_add ((Q p).le_of_opNorm_le (hQ p) _) le_rfl)
  have hy0 : y q = x q := by
    obtain ⟨v,hv⟩ := hPhase q
    change Q q (D q (x q)) = x q
    rw [← hv]
    have h := DFunLike.congr_fun (hDQ q) v
    change D q (Q q v) = v at h
    change Q q (D q (Q q v)) = Q q v
    exact congrArg (fun u : Y ↦ Q q u) h
  have hyBall : ∀ᶠ p in 𝓝 q, y p ∈ ball (0 : X) r :=
    hy (isOpen_ball.mem_nhds (hy0.symm ▸ hq))
  have hfy : Tendsto (fun p ↦ f p (y p)) (𝓝 q) (𝓝 0) := by
    have hp : (q,y q) ∈ (univ : Set α) ×ˢ ball (0 : X) r :=
      ⟨mem_univ _,hy0.symm ▸ hq⟩
    have hLocal := hF.continuousAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds hp)
    let path (p : α) : α × X := (p,y p)
    have hPath : ContinuousAt path q := continuousAt_id.prodMk hy
    have hComp : ContinuousAt (fun p ↦ f p (y p)) q :=
      ContinuousAt.comp' (f := path) (g := fun w : α × X ↦ f w.1 w.2) hLocal hPath
    simpa only [hy0,hZero q] using hComp.tendsto
  have hLimit : Tendsto (fun p ↦ 2*B*‖f p (y p)‖ + ‖y p-x q‖) (𝓝 q) (𝓝 0) := by
    have h1 := hfy.norm.const_mul (2*B)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1 hy
    rw [hy0] at h2
    simpa only [norm_zero,mul_zero,zero_add] using h1.add h2
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hLimit
  filter_upwards [hBall,hyBall] with p hx hp
  have hy' := ball_subset_closedBall hp
  have hu : ‖x p‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have hv : ‖y p‖ ≤ r := mem_closedBall_zero_iff.mp hy'
  have hc : ‖remainder (f p) (D p) (x p) - remainder (f p) (D p) (y p)‖ ≤
      (C*(2*r))*‖x p-y p‖ := by
    apply (hQuad p _ hx _ hy').trans
    gcongr
    linarith
  have hs : B*(C*(2*r)) ≤ 1/2 := by nlinarith only [hSmall]
  have he := norm_cylindrical_selectedZero_sub_trial_le (f p) (D p) (Q p) (x p) (y p)
    (hDQ p) (hPhase p) ⟨D p (x q),rfl⟩ (hZero p) hB (hQ p) hc hs
  calc
    ‖x p-x q‖ = ‖(x p-y p)+(y p-x q)‖ := by
      exact congrArg norm (by abel)
    _ ≤ ‖x p-y p‖ + ‖y p-x q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add he le_rfl

end JainFirst.StripGluing


/-- info: 'JainFirst.StripGluing.norm_cylindrical_selectedZero_sub_trial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripGluing.norm_cylindrical_selectedZero_sub_trial_le

/-- info: 'JainFirst.StripGluing.continuousAt_cylindrical_selectedPhaseZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.StripGluing.continuousAt_cylindrical_selectedPhaseZero
