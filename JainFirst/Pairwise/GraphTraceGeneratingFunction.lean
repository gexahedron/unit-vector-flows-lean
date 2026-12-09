module

public import JainFirst.Pairwise.GraphTraceSmoothInverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- A primitive of a smooth real function is smooth, by Mathlib's ordinary derivative criterion. -/
theorem contDiff_primitive {F G : ℝ → ℝ} (hs : ContDiff ℝ ∞ F)
    (hG : ∀ t, HasDerivAt G (F t) t) : ContDiff ℝ ∞ G := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (hG t).differentiableAt, ?_⟩
  have heq : deriv G = F := funext fun t => (hG t).deriv
  simpa only [heq] using hs

/-- The primitive identity along an arbitrary differentiable curve in handle parameters.
It is the chain rule for the actual formula, not an assumed differential-form identity. -/
theorem collarPrimitive_hasDerivAt_curve {F G r τ : ℝ → ℝ}
    (hG : ∀ t, HasDerivAt G (F t) t) {σ x r' τ' d : ℝ}
    (hr : HasDerivAt r r' x) (hτ : HasDerivAt τ τ' x)
    (hF : HasDerivAt F d (τ x)) (hσ : σ ^ 2 = 1) (hsmall : (r x) ^ 2 < 1) :
    HasDerivAt (fun y => collarPrimitive F G σ (r y) (τ y))
      ((-r x * τ x) * (r' * F (τ x) + r x * d * τ') +
        (σ * radialRoot (r x) * F (τ x) - σ * F (σ * radialRoot (r x) * τ x)) *
          (σ * (-r x / radialRoot (r x) * r') * τ x + σ * radialRoot (r x) * τ')) x := by
  have hroot := (radialRoot_hasDerivAt hsmall).comp x hr
  have ht := (hroot.const_mul σ).mul hτ
  have hp := (((hr.pow 2).mul hτ).mul (hF.comp x hτ))
  have hf := ((hG (τ x)).comp x hτ).sub hp |>.sub
    (((hG (σ * radialRoot (r x) * τ x)).comp x ht).const_mul σ)
  have hne : radialRoot (r x) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith : 0 < 1 - (r x) ^ 2)).ne'
  have hsq : radialRoot (r x) ^ 2 + (r x) ^ 2 = 1 := by
    dsimp [radialRoot]
    rw [Real.sq_sqrt (by linarith)]
    ring
  convert hf using 1
  · rfl
  · dsimp
    linear_combination
      r' * primitive_radial_coefficient σ (r x) (τ x) (F (τ x))
        (F (σ * radialRoot (r x) * τ x)) (radialRoot (r x)) hσ hne +
      τ' * primitive_longitudinal_coefficient σ (r x) (τ x) (F (τ x))
        (F (σ * radialRoot (r x) * τ x)) (radialRoot (r x)) d hσ hsq

def signedGraphPoint (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, σ * p.2)

def graphTau (F : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  graphInverse F (signedGraphPoint σ p)

def graphR (F : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  graphRadius F (signedGraphPoint σ p)

def graphGeneratingFunction (F G : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  collarPrimitive F G σ (graphR F σ p) (graphTau F σ p)

def graphP (F : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -graphR F σ p * graphTau F σ p

def graphEta (F : ℝ → ℝ) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  σ * radialRoot (graphR F σ p) * F (graphTau F σ p) - σ * F p.2

theorem contDiffAt_graphTau {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (σ : ℝ) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (graphTau F σ) p := by
  exact (contDiffAt_graphInverse hm hF hs habs hderiv (signedGraphPoint σ p) hq).comp p
    (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))

theorem contDiffAt_graphR {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (σ : ℝ) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (graphR F σ) p := by
  exact (contDiffAt_graphRadius hm hF hs habs hderiv (signedGraphPoint σ p) hq).comp p
    (contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd))

theorem graphR_sq_lt_quarter {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t)
    (σ : ℝ) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    (graphR F σ p) ^ 2 < 1 / 4 :=
  collar_ratio_sq_lt_quarter hm hF hq (graphTau F σ p)

theorem graph_reconstruct_q {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (σ : ℝ) (p : ℝ × ℝ) :
    graphR F σ p * F (graphTau F σ p) = p.1 :=
  graphRadius_reconstruct_q hm hF (signedGraphPoint σ p)

theorem graph_reconstruct_t {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hcont : Continuous F)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    σ * radialRoot (graphR F σ p) * graphTau F σ p = p.2 := by
  have h := graphRadius_reconstruct_t hm hF hcont (signedGraphPoint σ p) hq
  change graphTau F σ p * radialRoot (graphR F σ p) = σ * p.2 at h
  calc
    σ * radialRoot (graphR F σ p) * graphTau F σ p =
      σ * (graphTau F σ p * radialRoot (graphR F σ p)) := by ring
    _ = σ * (σ * p.2) := by rw [h]
    _ = p.2 := by rw [← mul_assoc, ← sq, hσ, one_mul]

theorem contDiffAt_graphGeneratingFunction {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (graphGeneratingFunction F G σ) p := by
  have ht := contDiffAt_graphTau hm hF hs habs hderiv σ p hq
  have hr := contDiffAt_graphR hm hF hs habs hderiv σ p hq
  have hsmall := graphR_sq_lt_quarter hm hF σ p hq
  have hroot : ContDiffAt ℝ ∞ (fun z => radialRoot (graphR F σ z)) p :=
    (contDiffAt_const.sub (hr.pow 2)).sqrt (by linarith)
  have hGs := contDiff_primitive hs hG
  exact ((hGs.contDiffAt.comp p ht).sub (((hr.pow 2).mul ht).mul
    (hs.contDiffAt.comp p ht))).sub
    (contDiffAt_const.mul (hGs.contDiffAt.comp p ((contDiffAt_const.mul hroot).mul ht)))

/-- Pulling the explicit primitive through the actual inverse chart gives p dq + eta dt
along every differentiable base path. The reconstruction equations are differentiated
here, so no derivatives of an unspecified inverse are postulated. -/
theorem graphGeneratingFunction_hasDerivAt_path {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {p : ℝ → ℝ × ℝ} {p' : ℝ × ℝ} {x : ℝ}
    (hp : HasDerivAt p p' x) (hq : |(p x).1| < m / 2) :
    HasDerivAt (fun y => graphGeneratingFunction F G σ (p y))
      (graphP F σ (p x) * p'.1 + graphEta F σ (p x) * p'.2) x := by
  let r : ℝ → ℝ := fun y => graphR F σ (p y)
  let τ : ℝ → ℝ := fun y => graphTau F σ (p y)
  let r' := fderiv ℝ (graphR F σ) (p x) p'
  let τ' := fderiv ℝ (graphTau F σ) (p x) p'
  let d := deriv F (τ x)
  have hr : HasDerivAt r r' x :=
    ((contDiffAt_graphR hm hF hs habs hderiv σ (p x) hq).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x hp
  have hτ : HasDerivAt τ τ' x :=
    ((contDiffAt_graphTau hm hF hs habs hderiv σ (p x) hq).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x hp
  have hFd : HasDerivAt F d (τ x) := (hs.differentiable (by simp) (τ x)).hasDerivAt
  have hsmall : (r x) ^ 2 < 1 :=
    lt_trans (graphR_sq_lt_quarter hm hF σ (p x) hq) (by norm_num)
  have hroot := (radialRoot_hasDerivAt hsmall).comp x hr
  have hQcalc := hr.mul (hFd.comp x hτ)
  have hQ : HasDerivAt (fun y => (p y).1)
      (r' * F (τ x) + r x * (d * τ')) x :=
    hQcalc.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (fun y => (graph_reconstruct_q hm hF σ (p y)).symm))
  have hpQ : HasDerivAt (fun y => (p y).1) p'.1 x :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hp
  have hQval : r' * F (τ x) + r x * d * τ' = p'.1 := by
    have h := hQ.unique hpQ
    nlinarith only [h]
  have hTcalc := (hroot.const_mul σ).mul hτ
  have hband : ∀ᶠ y in 𝓝 x, |(p y).1| < m / 2 :=
    hp.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds hq)
  have heq : (fun y => (p y).2) =ᶠ[𝓝 x]
      (fun y => σ * radialRoot (r y) * τ y) := by
    filter_upwards [hband] with y hy
    exact (graph_reconstruct_t hm hF hs.continuous σ hσ (p y) hy).symm
  have hT : HasDerivAt (fun y => (p y).2)
      (σ * (-r x / radialRoot (r x) * r') * τ x +
        σ * radialRoot (r x) * τ') x := hTcalc.congr_of_eventuallyEq heq
  have hpT : HasDerivAt (fun y => (p y).2) p'.2 x :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hp
  have hTval := hT.unique hpT
  have hphi := collarPrimitive_hasDerivAt_curve hG hr hτ hFd hσ hsmall
  rw [hQval, hTval] at hphi
  have hrec : σ * radialRoot (r x) * τ x = (p x).2 :=
    graph_reconstruct_t hm hF hs.continuous σ hσ (p x) hq
  rw [hrec] at hphi
  exact hphi

/-- The actual Frechet derivative of the graph generating function is the canonical
one-form of the edge collar. This closes the primitive-to-graph coordinate adapter. -/
theorem graphGeneratingFunction_hasFDerivAt {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    HasFDerivAt (graphGeneratingFunction F G σ)
      (graphP F σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        graphEta F σ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hd := ((contDiffAt_graphGeneratingFunction hm hF hs habs hderiv hG σ p hq).differentiableAt (by simp)).hasFDerivAt
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hcalc := graphGeneratingFunction_hasDerivAt_path hm hF hs habs hderiv hG σ hσ hline
    (by simpa using hq)
  have hd' : HasFDerivAt (graphGeneratingFunction F G σ)
      (fderiv ℝ (graphGeneratingFunction F G σ) p) (p + (0 : ℝ) • v) := by
    simpa using hd
  have hknown := hd'.comp_hasDerivAt 0 hline
  simpa using hknown.unique hcalc


end
end JainFirst.Pairwise.GraphTrace
