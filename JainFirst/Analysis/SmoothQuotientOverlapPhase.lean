module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! A scalar phase determines a smooth displacement around an arbitrary
matched overlap point, rather than only around displacement zero. -/

public noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- At a zero with nonzero displacement derivative, the displacement
matching the target phase is a smooth and locally unique function of
source coordinates. An arbitrary already matched displacement is allowed. -/
theorem exists_smoothOverlapPhase
    {phase : X × ℝ → ℝ} {x₀ : X} {a₀ slope : ℝ}
    (hSmooth : ContDiffAt ℝ ∞ phase (x₀,a₀))
    (hZero : phase (x₀,a₀) = 0)
    (hSlope : HasDerivAt (fun a ↦ phase (x₀,a)) slope a₀) (hSlope₀ : slope ≠ 0) :
    ∃ move : X → ℝ, move x₀ = a₀ ∧ ContDiffAt ℝ ∞ move x₀ ∧
      (∀ᶠ x in 𝓝 x₀, phase (x,move x) = 0) ∧
      (∀ᶠ q in 𝓝 (x₀,a₀), phase q = 0 ↔ move q.1 = q.2) := by
  let D := fderiv ℝ phase (x₀,a₀)
  let ins : ℝ → X × ℝ := fun a ↦ (x₀,a)
  have hIns : HasFDerivAt ins (ContinuousLinearMap.inr ℝ X ℝ) a₀ :=
    (hasFDerivAt_const (c := x₀) a₀).prodMk (hasFDerivAt_id a₀)
  have hDAt : HasFDerivAt phase D (x₀,a₀) := (hSmooth.differentiableAt (by simp)).hasFDerivAt
  have hPartial : HasFDerivAt (fun a ↦ phase (x₀,a))
      (D.comp (ContinuousLinearMap.inr ℝ X ℝ)) a₀ := hDAt.comp a₀ hIns
  have hLin : D.comp (ContinuousLinearMap.inr ℝ X ℝ) =
      slope • ContinuousLinearMap.id ℝ ℝ := by
    have hh := hPartial.unique hSlope.hasFDerivAt
    rw [hh]
    ext
    simp [mul_comm]
  have hInvertible : (D.comp (ContinuousLinearMap.inr ℝ X ℝ)).IsInvertible := by
    rw [hLin, ContinuousLinearMap.isInvertible_smul_iff hSlope₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let move := hSmooth.implicitFunction (by simp) hInvertible
  refine ⟨move,hSmooth.implicitFunction_apply_self _ _,hSmooth.contDiffAt_implicitFunction _ _,?_,?_⟩
  · simpa only [hZero] using hSmooth.eventually_apply_implicitFunction (by simp) hInvertible
  · simpa only [hZero] using hSmooth.eventually_apply_eq_iff_implicitFunction (by simp) hInvertible

/-- If the target coordinate agrees locally with smooth observations of
the phase-matched representative, then the actual overlap is smooth.
The hypothesis identifies a transition, rather than imposing smoothness
of translation on an ambient weighted function space. -/
theorem contDiffAt_of_phaseMatchedObservation
    {phase : X × ℝ → ℝ} {observed : X × ℝ → Y} {transition : X → Y}
    {x₀ : X} {a₀ slope : ℝ}
    (hSmooth : ContDiffAt ℝ ∞ phase (x₀,a₀))
    (hZero : phase (x₀,a₀) = 0)
    (hSlope : HasDerivAt (fun a ↦ phase (x₀,a)) slope a₀) (hSlope₀ : slope ≠ 0)
    (hObs : ContDiffAt ℝ ∞ observed (x₀,a₀))
    (hMatch : ∀ᶠ q in 𝓝 (x₀,a₀), phase q = 0 → transition q.1 = observed q) :
    ContDiffAt ℝ ∞ transition x₀ := by
  obtain ⟨move,hm₀,hm,hRoot,_⟩ := exists_smoothOverlapPhase hSmooth hZero hSlope hSlope₀
  have hPair : ContDiffAt ℝ ∞ (fun x ↦ (x,move x)) x₀ := contDiffAt_id.prodMk hm
  have hTend : Tendsto (fun x ↦ (x,move x)) (𝓝 x₀) (𝓝 (x₀,a₀)) := by
    simpa only [hm₀] using hPair.continuousAt.tendsto
  have hEq : transition =ᶠ[𝓝 x₀] (fun x ↦ observed (x,move x)) := by
    filter_upwards [hTend.eventually hMatch,hRoot] with x hx hzero
    exact hx hzero
  apply ContDiffAt.congr_of_eventuallyEq _ hEq
  apply ContDiffAt.comp x₀ _ hPair
  simpa only [hm₀] using hObs

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.exists_smoothOverlapPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_smoothOverlapPhase

/-- info: 'JainFirst.Analysis.contDiffAt_of_phaseMatchedObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.contDiffAt_of_phaseMatchedObservation
