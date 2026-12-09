module

public import JainFirst.Pairwise.BalancedStripApplication
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Ordinary differentiation of the balanced first-order strip equations.
The second-order cotangent equation is a conclusion, not an input. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace JainFirst.Simplification12

set_option backward.isDefEq.respectTransparency false

/-- Restriction to a line with constant velocity evaluates the Hessian on
that velocity twice. -/
theorem second_deriv_comp_constant_velocity
    {f : ℝ × ℝ → ℝ} {l : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {a : ℝ}
    (hf : ContDiffAt ℝ 2 f (l a)) (hl : ∀ r, HasDerivAt l v r) :
    deriv (deriv (fun r ↦ f (l r))) a = fderiv ℝ (fderiv ℝ f) (l a) v v := by
  have hdf := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (l a) hdf.hasFDerivAt
  have hd := heval.comp_hasDerivAt a (hl a)
  have hnear : ∀ᶠ y in 𝓝 (l a), DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have he : deriv (fun r ↦ f (l r)) =ᶠ[𝓝 a] fun r ↦ fderiv ℝ f (l r) v := by
    filter_upwards [(hl a).continuousAt.eventually hnear] with r hr
    exact (hr.hasFDerivAt.comp_hasDerivAt r (hl r)).deriv
  rw [he.deriv_eq]
  exact hd.deriv

/-- The two balanced first-order equations imply the exact second-order
equation for the cotangent coordinate, using symmetry of the Hessian. -/
theorem balanced_second_order_equation
    {q p : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (ε : ℝ)
    (hq : ContDiffAt ℝ 2 q z) (hp : ContDiffAt ℝ 2 p z)
    (he : ∀ᶠ w in 𝓝 z,
      fderiv ℝ q w (1,0)-fderiv ℝ p w (0,1)=ε*Real.sin (q w)*Real.cos (p w) ∧
      fderiv ℝ p w (1,0)+fderiv ℝ q w (0,1)=ε*Real.cos (q w)*Real.sin (p w)) :
    deriv (deriv (fun s ↦ p (s,z.2))) z.1 +
      deriv (deriv (fun t ↦ p (z.1,t))) z.2 -
      2*ε*Real.cos (q z)*Real.cos (p z)*deriv (fun s ↦ p (s,z.2)) z.1 +
      ε^2*(Real.sin (p z)*Real.cos (p z))=0 := by
  let eS : ℝ × ℝ := (1,0)
  let eT : ℝ × ℝ := (0,1)
  have hqd := (hq.differentiableAt (by norm_num)).hasFDerivAt
  have hpd := (hp.differentiableAt (by norm_num)).hasFDerivAt
  have hqdd := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hpdd := ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have hqs := (ContinuousLinearMap.apply ℝ ℝ eS).hasFDerivAt.comp z hqdd
  have hqt := (ContinuousLinearMap.apply ℝ ℝ eT).hasFDerivAt.comp z hqdd
  have hps := (ContinuousLinearMap.apply ℝ ℝ eS).hasFDerivAt.comp z hpdd
  have hpt := (ContinuousLinearMap.apply ℝ ℝ eT).hasFDerivAt.comp z hpdd
  have hAr := (hqd.sin.const_mul ε).mul hpd.cos
  have hBr := (hqd.cos.const_mul ε).mul hpd.sin
  have hA := (hqs.sub hpt).unique (hAr.congr_of_eventuallyEq (he.mono fun _ h ↦ h.1))
  have hB := (hps.add hqt).unique (hBr.congr_of_eventuallyEq (he.mono fun _ h ↦ h.2))
  have hAd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L eT) hA
  have hBd := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L eS) hB
  change fderiv ℝ (fderiv ℝ q) z eT eS - fderiv ℝ (fderiv ℝ p) z eT eT =
    (ε*Real.sin (q z))*(-Real.sin (p z)*fderiv ℝ p z eT) +
      Real.cos (p z)*(ε*(Real.cos (q z)*fderiv ℝ q z eT)) at hAd
  change fderiv ℝ (fderiv ℝ p) z eS eS + fderiv ℝ (fderiv ℝ q) z eS eT =
    (ε*Real.cos (q z))*(Real.cos (p z)*fderiv ℝ p z eS) +
      Real.sin (p z)*(ε*(-Real.sin (q z)*fderiv ℝ q z eS)) at hBd
  have hsym := (hq.isSymmSndFDerivAt (by norm_num)).eq eS eT
  have h0 := he.self_of_nhds
  have hlineS (r : ℝ) : HasDerivAt (fun s : ℝ ↦ (s,z.2)) eS r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r z.2)
  have hlineT (r : ℝ) : HasDerivAt (fun t : ℝ ↦ (z.1,t)) eT r :=
    (hasDerivAt_const r z.1).prodMk (hasDerivAt_id r)
  have hss := second_deriv_comp_constant_velocity (l := fun s ↦ (s,z.2)) hp hlineS
  have htt := second_deriv_comp_constant_velocity (l := fun t ↦ (z.1,t)) hp hlineT
  have hs := (hpd.comp_hasDerivAt z.1 (hlineS z.1)).deriv
  change deriv (fun s ↦ p (s,z.2)) z.1 = fderiv ℝ p z eS at hs
  rw [hss,htt,hs]
  linear_combination hBd-hAd-hsym-ε*Real.sin (q z)*Real.sin (p z)*h0.1-
    ε*Real.cos (q z)*Real.cos (p z)*h0.2-
    ε^2*Real.sin (p z)*Real.cos (p z)*(Real.sin_sq_add_cos_sq (q z))

end JainFirst.Simplification12
