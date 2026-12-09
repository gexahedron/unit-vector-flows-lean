module

public import JainFirst.Floer.SpatialJetOperations
public import JainFirst.Floer.DiscAnalysis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Compact-disc jets restrict to all real angular jets of the entire
physical boundary, also paired with the varying structure parameter. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

/-- The literal complex source point specified by a real boundary angle. -/
abbrev boundaryPhase (θ : ℝ) : ℂ := (Circle.exp θ : ℂ)

theorem contDiff_boundaryPhase : ContDiff ℝ ∞ boundaryPhase := by
  have he : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)
  rw [show boundaryPhase = (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) from
    funext fun t ↦ Circle.coe_exp t]
  exact he

theorem mapsTo_boundaryPhase : MapsTo boundaryPhase univ closedDisc := fun θ _ ↦
  sphere_subset_closedBall (Circle.exp θ).property

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Given actual closed-disc jet convergence, every bounded angular
interval has all the angular jets of the varying maps with the parameter. -/
theorem boundaryTrace_tendstoUniformlyOn_jets (t : ℕ → T) (ht : Tendsto t atTop (𝓝 0))
    (f : ℕ → ℂ → V) (f₀ : ℂ → V)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) closedDisc) (hf₀ : ContDiffOn ℝ ∞ f₀ closedDisc)
    (hj : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) closedDisc)
      (iteratedFDerivWithin ℝ k f₀ closedDisc) atTop closedDisc) (K : Set ℝ) (hK : IsCompact K) :
    (∀ᶠ n in atTop, ContDiff ℝ ∞ (fun θ ↦ (t n, f n (boundaryPhase θ)))) ∧
      ContDiff ℝ ∞ (fun θ ↦ ((0 : T), f₀ (boundaryPhase θ))) ∧
      ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDeriv ℝ k (fun θ ↦ (t n, f n (boundaryPhase θ))))
        (iteratedFDeriv ℝ k (fun θ ↦ ((0 : T), f₀ (boundaryPhase θ)))) atTop K := by
  have hD : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos
  have hsmall : ∀ᶠ n in atTop, ContDiff ℝ ∞ (f n ∘ boundaryPhase) := hf.mono fun n hn ↦
    contDiffOn_univ.1 (hn.comp contDiff_boundaryPhase.contDiffOn mapsTo_boundaryPhase)
  have h0 : ContDiff ℝ ∞ (f₀ ∘ boundaryPhase) :=
    contDiffOn_univ.1 (hf₀.comp contDiff_boundaryPhase.contDiffOn mapsTo_boundaryPhase)
  have hjphase (j : ℕ) : TendstoUniformlyOn
      (fun _ : ℕ ↦ iteratedFDerivWithin ℝ j boundaryPhase univ)
      (iteratedFDerivWithin ℝ j boundaryPhase univ) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  have hjtrace (j : ℕ) : TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ j (f n ∘ boundaryPhase) univ)
      (iteratedFDerivWithin ℝ j (f₀ ∘ boundaryPhase) univ) atTop K := by
    have hm (x : ℝ) : ∀ᶠ y in 𝓝[(univ : Set ℝ)] x, boundaryPhase y ∈ closedDisc :=
      .of_forall fun _ ↦ mapsTo_boundaryPhase (mem_univ _)
    exact tendstoUniformlyOn_iteratedFDerivWithin_comp uniqueDiffOn_univ hD hK (subset_univ _) Subset.rfl
      contDiff_boundaryPhase.contDiffOn hf₀ (mapsTo_boundaryPhase.mono_left (subset_univ _))
      (fun x _ ↦ hm x) (.of_forall fun _ ↦ mapsTo_boundaryPhase.mono_left (subset_univ _))
      (.of_forall fun _ x _ ↦ hm x)
      (.of_forall fun _ _ _ ↦ contDiff_boundaryPhase.contDiffAt.contDiffWithinAt)
      (hf.mono fun _ hn x hx ↦ hn x hx) hjphase hj j
  have hjt (j : ℕ) : TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ j (fun _ : ℝ ↦ t n) univ)
      (iteratedFDerivWithin ℝ j (fun _ : ℝ ↦ (0 : T)) univ) atTop K := by
    cases j with
    | zero =>
      simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using
        (ht.tendstoUniformlyOn_const (s := K) : TendstoUniformlyOn (fun n (_ : ℝ) ↦ t n) (fun _ ↦ 0) atTop K)
    | succ j =>
      simp only [iteratedFDerivWithin_univ, iteratedFDeriv_succ_const]
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  refine ⟨hsmall.mono (fun n hn ↦ contDiff_const.prodMk hn), contDiff_const.prodMk h0, ?_⟩
  intro k
  have h := tendstoUniformlyOn_iteratedFDerivWithin_prodMk uniqueDiffOn_univ (subset_univ _)
    contDiffOn_const h0.contDiffOn
    (hsmall.mono fun n hn _ _ ↦ ⟨contDiffWithinAt_const, hn.contDiffAt.contDiffWithinAt⟩)
    hjt hjtrace k
  simpa only [iteratedFDerivWithin_univ, Function.comp_apply] using h

end JainFirst.PaperFaithful.Pearl2.Incidence
