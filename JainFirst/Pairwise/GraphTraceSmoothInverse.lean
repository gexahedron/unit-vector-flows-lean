module

public import JainFirst.Pairwise.GraphTraceInverse
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open Set Filter
open scoped Topology ContDiff

/-- The explicit scalar equation for the inverse of the edge collar projection. -/
def traceImplicit (F : ℝ → ℝ) (u : (ℝ × ℝ) × ℝ) : ℝ :=
  graphCoordinate u.1.1 F u.2 - u.1.2

theorem contDiffAt_traceImplicit {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (u : (ℝ × ℝ) × ℝ) (hq : |u.1.1| < m / 2) :
    ContDiffAt ℝ ∞ (traceImplicit F) u := by
  have hr := collar_ratio_sq_lt_quarter hm hF hq u.2
  have hrad : 1 - (u.1.1 / F u.2) ^ 2 ≠ 0 := by linarith
  have hden : F u.2 ≠ 0 := (hm.trans_le (hF u.2)).ne'
  have hdiv : ContDiffAt ℝ ∞ (fun v : (ℝ × ℝ) × ℝ => v.1.1 / F v.2) u :=
    contDiffAt_fst.fst.div (hs.contDiffAt.comp u contDiffAt_snd) hden
  exact (contDiffAt_snd.mul ((contDiffAt_const.sub (hdiv.pow 2)).sqrt hrad)).sub
    contDiffAt_fst.snd

/-- The implicit function theorem applies to the actual edge equation; invertibility
is obtained from the positive derivative already proved for the explicit projection. -/
theorem traceImplicit_partial_invertible {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (u : (ℝ × ℝ) × ℝ) (hq : |u.1.1| < m / 2) :
    (fderiv ℝ (traceImplicit F) u ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  have hd : Differentiable ℝ F := hs.differentiable (by simp)
  have hpos := graphCoordinate_deriv_positive_of_bounds
    (hd u.2).hasDerivAt (hm.trans_le (hF u.2)) (habs u.2) (hderiv u.2)
    (collar_ratio_sq_lt_quarter hm hF hq u.2)
  have hg : HasDerivAt (graphCoordinate u.1.1 F)
      (deriv (graphCoordinate u.1.1 F) u.2) u.2 :=
    (differentiableAt_of_deriv_ne_zero hpos.ne').hasDerivAt
  have hscalar : HasDerivAt (fun z => traceImplicit F (u.1, z))
      (deriv (graphCoordinate u.1.1 F) u.2) u.2 := hg.sub_const u.1.2
  have hcomp : HasFDerivAt (fun z => traceImplicit F (u.1, z))
      (fderiv ℝ (traceImplicit F) u ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) u.2 := by
    simpa only [Function.comp_def, Prod.mk.eta] using
      ((contDiffAt_traceImplicit hm hF hs u hq).differentiableAt (by simp)).hasFDerivAt.comp
        u.2 ((hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2))
  rw [hcomp.unique (hscalar.hasFDerivAt_equiv hpos.ne')]
  exact ContinuousLinearMap.isInvertible_equiv

/-- The globally chosen inverse of the collar projection is jointly smooth in the
base variables (q,t), not merely separately continuous at each fixed q. -/
theorem contDiffAt_graphInverse {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (graphInverse F) p := by
  let a := graphInverse F p
  let u : (ℝ × ℝ) × ℝ := (p, a)
  have hd : Differentiable ℝ F := hs.differentiable (by simp)
  have hzero : traceImplicit F u = 0 := by
    dsimp [traceImplicit, u, a]
    rw [graphCoordinate_graphInverse hm hF hs.continuous p hq, sub_self]
  have hdiff : ContDiffAt ℝ ∞ (traceImplicit F) u :=
    contDiffAt_traceImplicit hm hF hs u hq
  have hinv := traceImplicit_partial_invertible hm hF hs habs hderiv u hq
  have hloc := hdiff.eventually_apply_implicitFunction (by simp) hinv
  have hsm := hdiff.contDiffAt_implicitFunction (by simp) hinv
  have hband : ∀ᶠ p' : ℝ × ℝ in 𝓝 p, |p'.1| < m / 2 :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hq
  apply hsm.congr_of_eventuallyEq
  filter_upwards [hloc, hband] with p' hroot hq'
  apply (graphCoordinate_strictMono hm hF hq' habs hderiv hd).injective
  rw [graphCoordinate_graphInverse hm hF hs.continuous p' hq']
  rw [hzero] at hroot
  exact (sub_eq_zero.mp hroot).symm

theorem contDiffOn_graphInverse {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1) :
    ContDiffOn ℝ ∞ (graphInverse F) {p : ℝ × ℝ | |p.1| < m / 2} := by
  intro p hp
  exact (contDiffAt_graphInverse hm hF hs habs hderiv p hp).contDiffWithinAt

/-- The original radial parameter in the unique graph coordinates. -/
def graphRadius (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / F (graphInverse F p)

theorem contDiffAt_graphRadius {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (graphRadius F) p :=
  contDiffAt_fst.div
    (hs.contDiffAt.comp p (contDiffAt_graphInverse hm hF hs habs hderiv p hq))
    (hm.trans_le (hF (graphInverse F p))).ne'

/-- This is the actual reconstruction equation q=rF(τ) for the graph chart. -/
theorem graphRadius_reconstruct_q {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (p : ℝ × ℝ) :
    graphRadius F p * F (graphInverse F p) = p.1 := by
  exact div_mul_cancel₀ _ (hm.trans_le (hF (graphInverse F p))).ne'

/-- The other reconstruction equation t=τ sqrt(1-r²). -/
theorem graphRadius_reconstruct_t {F : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hcont : Continuous F)
    (p : ℝ × ℝ) (hq : |p.1| < m / 2) :
    graphInverse F p * Real.sqrt (1 - (graphRadius F p) ^ 2) = p.2 :=
  graphCoordinate_graphInverse hm hF hcont p hq


end
end JainFirst.Pairwise.GraphTrace
