module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! A transverse disc-centre contact has a unique nearby zero in the
source. The quantitative version uses the closed ball and therefore also
applies to sequences of maps without a differentiable parameter. -/

public noncomputable section

open Filter Function Metric Set
open scoped NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem existsUnique_contact_of_close_to_id (r : ℝ) (hr : 0 < r) (f : E → E)
    (hf : ∀ x ∈ closedBall (0 : E) r, DifferentiableAt ℝ f x)
    (h₀ : ∀ x ∈ closedBall (0 : E) r, ‖x - f x‖ ≤ r)
    (h₁ : ∀ x ∈ closedBall (0 : E) r, ‖ContinuousLinearMap.id ℝ E - fderiv ℝ f x‖ ≤ 1 / 2) :
    ∃! x, x ∈ closedBall (0 : E) r ∧ f x = 0 := by
  let K := closedBall (0 : E) r
  let F : E → E := fun x ↦ x - f x
  have hF : MapsTo F K K := fun x hx ↦ mem_closedBall_zero_iff.2 (h₀ x hx)
  have hDeriv (x : E) (hx : x ∈ K) :
      HasFDerivAt F (ContinuousLinearMap.id ℝ E - fderiv ℝ f x) x :=
    (hasFDerivAt_id x).sub (hf x hx).hasFDerivAt
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) F K := by
    apply (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (hDeriv x hx).differentiableAt)
    intro x hx
    rw [(hDeriv x hx).fderiv]
    exact_mod_cast h₁ x hx
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hF.restrict F K K) :=
    ⟨by norm_num, fun x y ↦ hlip x.property y.property⟩
  obtain ⟨x, hx, hFx, -, -⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hF hc (mem_closedBall_self hr.le) (edist_ne_top _ _)
  have he : f x = 0 := by
    change x - f x = x at hFx
    exact sub_eq_self.mp hFx
  refine ⟨x, ⟨hx, he⟩, fun y hy ↦ ?_⟩
  have hfix (a : E) (ha : a ∈ K) (h : f a = 0) :
      IsFixedPt (hF.restrict F K K) ⟨a, ha⟩ := Subtype.ext (by simp [F, h])
  exact congrArg Subtype.val (hc.fixedPoint_unique' (hfix y hy.1 hy.2) (hfix x hx he))

/-- Uniform (C^1) convergence to a linear isomorphism gives one actual
source contact near the base centre. The chosen contacts themselves converge
to zero. This uses no differentiability in the sequence parameter. -/
theorem exists_eventually_unique_contact_of_uniformC1
    (r : ℝ) (hr : 0 < r) (f : ℕ → E → E) (L : E ≃L[ℝ] E)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : E) r, DifferentiableAt ℝ (f n) x)
    (hval : TendstoUniformlyOn f L atTop (closedBall 0 r))
    (hder : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x)
      (fun _ ↦ L.toContinuousLinearMap) atTop (closedBall 0 r)) :
    ∃ a : ℕ → E, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, a n ∈ closedBall (0 : E) r ∧ f n (a n) = 0 ∧
        ∀ x ∈ closedBall (0 : E) r, f n x = 0 → x = a n := by
  let g (n : ℕ) : E → E := L.symm ∘ f n
  have hL : (L.symm.toContinuousLinearMap).comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by ext x; exact L.symm_apply_apply x
  have hV : TendstoUniformlyOn g id atTop (closedBall 0 r) := by
    have h := L.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hval
    have he : (L.symm.toContinuousLinearMap : E → E) ∘ L = id := funext L.symm_apply_apply
    rw [he] at h
    exact h
  have hD' : TendstoUniformlyOn
      (fun n x ↦ (L.symm.toContinuousLinearMap).comp (fderiv ℝ (f n) x))
      (fun _ ↦ ContinuousLinearMap.id ℝ E) atTop (closedBall 0 r) := by
    let A := ContinuousLinearMap.compL ℝ E E E L.symm.toContinuousLinearMap
    have h := A.uniformContinuous.comp_tendstoUniformlyOn hder
    change TendstoUniformlyOn
      (fun n x ↦ (L.symm.toContinuousLinearMap).comp (fderiv ℝ (f n) x))
      (fun _ ↦ (L.symm.toContinuousLinearMap).comp L.toContinuousLinearMap) atTop _ at h
    rwa [hL] at h
  have hU : ∀ᶠ n in atTop, ∃! x, x ∈ closedBall (0 : E) r ∧ f n x = 0 := by
    filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hV r hr,
      Metric.tendstoUniformlyOn_iff.1 hD' (1 / 2) (by norm_num)] with n hfn hv hd
    have hdiff (x : E) (hx : x ∈ closedBall (0 : E) r) :
        HasFDerivAt (g n) ((L.symm.toContinuousLinearMap).comp (fderiv ℝ (f n) x)) x :=
      L.symm.toContinuousLinearMap.hasFDerivAt.comp x (hfn x hx).hasFDerivAt
    have h := existsUnique_contact_of_close_to_id r hr (g n)
      (fun x hx ↦ (hdiff x hx).differentiableAt)
      (fun x hx ↦ by simpa only [dist_eq_norm, id_eq, norm_sub_rev] using (hv x hx).le)
      (fun x hx ↦ by rw [(hdiff x hx).fderiv]; simpa only [dist_eq_norm, norm_sub_rev] using (hd x hx).le)
    simpa only [g, Function.comp_apply, L.symm.map_eq_zero_iff] using h
  classical
  let P (n : ℕ) := ∃! x, x ∈ closedBall (0 : E) r ∧ f n x = 0
  let a (n : ℕ) : E := if h : P n then h.exists.choose else 0
  have ha : ∀ᶠ n in atTop, a n ∈ closedBall (0 : E) r ∧ f n (a n) = 0 ∧
      ∀ x ∈ closedBall (0 : E) r, f n x = 0 → x = a n := by
    filter_upwards [hU] with n hn
    have hs : a n ∈ closedBall (0 : E) r ∧ f n (a n) = 0 := by
      simpa only [a, dite_eq_left (show P n from hn)] using hn.exists.choose_spec
    exact ⟨hs.1, hs.2, fun x hx hfx ↦ hn.unique ⟨hx, hfx⟩ hs⟩
  refine ⟨a, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, ha⟩
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.1 hV ε hε] with n hn hv
  have hz : g n (a n) = 0 := by
    change L.symm (f n (a n)) = 0
    rw [hn.2.1, map_zero]
  simpa only [id_eq, hz, dist_comm] using hv (a n) hn.1

end JainFirst.PaperFaithful.Pearl2
