module

public import JainFirst.Pairwise.GraphTraceGeneratingFunction
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace JainFirst.Pairwise.GraphTrace

noncomputable section

open Set Filter
open scoped Topology ContDiff

abbrev TraceBase := ℝ × ℝ
abbrev TraceCotangent := TraceBase × (TraceBase →L[ℝ] ℝ)

/-- The standard cotangent symplectic form, in base/covector coordinates. -/
def traceCotangentForm (u v : TraceCotangent) : ℝ := v.2 u.1 - u.2 v.1

/-- The actual edge collar in the area coordinates constructed in revision 12. -/
def edgeExactGraph (F : ℝ → ℝ) (σ : ℝ) (p : TraceBase) : TraceCotangent :=
  (p, graphP F σ p • ContinuousLinearMap.fst ℝ ℝ ℝ +
    graphEta F σ p • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem edgeExactGraph_injective (F : ℝ → ℝ) (σ : ℝ) :
    Function.Injective (edgeExactGraph F σ) := by
  intro p q hpq
  exact congrArg Prod.fst hpq

theorem edgeExactGraph_eq_jet_eventually {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < m / 2) :
    edgeExactGraph F σ =ᶠ[𝓝 p]
      (fun z => (z, fderiv ℝ (graphGeneratingFunction F G σ) z)) := by
  have hband : ∀ᶠ z : TraceBase in 𝓝 p, |z.1| < m / 2 :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hq
  filter_upwards [hband] with z hz
  exact congrArg (Prod.mk z)
    (graphGeneratingFunction_hasFDerivAt hm hF hs habs hderiv hG σ hσ z hz).fderiv.symm

theorem contDiffAt_edgeExactGraph {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < m / 2) :
    ContDiffAt ℝ ∞ (edgeExactGraph F σ) p := by
  have hf := contDiffAt_graphGeneratingFunction hm hF hs habs hderiv hG σ p hq
  have hj : ContDiffAt ℝ ∞
      (fun z => (z, fderiv ℝ (graphGeneratingFunction F G σ) z)) p :=
    contDiffAt_id.prodMk (hf.fderiv_right (by simp))
  exact hj.congr_of_eventuallyEq
    (edgeExactGraph_eq_jet_eventually hm hF hs habs hderiv hG σ hσ p hq)

theorem edgeExactGraph_hasFDerivAt {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < m / 2) :
    HasFDerivAt (edgeExactGraph F σ)
      ((ContinuousLinearMap.id ℝ TraceBase).prod
        (fderiv ℝ (fderiv ℝ (graphGeneratingFunction F G σ)) p)) p := by
  have hf := contDiffAt_graphGeneratingFunction hm hF hs habs hderiv hG σ p hq
  have hdf : DifferentiableAt ℝ (fderiv ℝ (graphGeneratingFunction F G σ)) p :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact ((hasFDerivAt_id p).prodMk hdf.hasFDerivAt).congr_of_eventuallyEq
    (edgeExactGraph_eq_jet_eventually hm hF hs habs hderiv hG σ hσ p hq)

/-- The actual collar graph has injective differential, so its parametrization has no singularity. -/
theorem edgeExactGraph_fderiv_injective {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < m / 2) :
    Function.Injective (fderiv ℝ (edgeExactGraph F σ) p) := by
  rw [(edgeExactGraph_hasFDerivAt hm hF hs habs hderiv hG σ hσ p hq).fderiv]
  intro v w hvw
  exact congrArg Prod.fst hvw

/-- The canonical symplectic form pulls back to zero on the actual graph collar.
This uses Mathlib's Hessian symmetry for the proved smooth generating function. -/
theorem edgeExactGraph_pullback_zero {F G : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hF : ∀ t, m ≤ F t) (hs : ContDiff ℝ ∞ F)
    (habs : ∀ t, |t| ≤ F t) (hderiv : ∀ t, |deriv F t| ≤ 1)
    (hG : ∀ t, HasDerivAt G (F t) t)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (p : TraceBase) (hq : |p.1| < m / 2)
    (v w : TraceBase) :
    traceCotangentForm (fderiv ℝ (edgeExactGraph F σ) p v)
      (fderiv ℝ (edgeExactGraph F σ) p w) = 0 := by
  rw [(edgeExactGraph_hasFDerivAt hm hF hs habs hderiv hG σ hσ p hq).fderiv]
  have hsym := (contDiffAt_graphGeneratingFunction hm hF hs habs hderiv hG σ p hq).isSymmSndFDerivAt (by simp)
  exact sub_eq_zero.mpr (hsym w v)


end
end JainFirst.Pairwise.GraphTrace
