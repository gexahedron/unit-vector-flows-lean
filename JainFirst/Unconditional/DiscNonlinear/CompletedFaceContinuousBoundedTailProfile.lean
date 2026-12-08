module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-! A jointly continuous real-longitudinal family with fixed constant
tails is continuous in the operator-sup topology. One compact interval
contains the support of every longitudinal variation. -/

@[expose] public noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false

/-- Curry the genuine compact interval and extend back by the literal clamp.
The pointwise readback hypothesis identifies the extension with the original
function, so no profile or norm is substituted. -/
theorem exists_continuous_boundedProfile_of_clamp
    {α B : Type*} [TopologicalSpace α] [PseudoMetricSpace B]
    (f : α → ℝ → B) {L U : ℝ} (hLU : L ≤ U)
    (hC : Continuous (fun p : α × Icc L U ↦ f p.1 p.2))
    (hf : ∀ a s, f a ((projIcc L U hLU s : Icc L U) : ℝ) = f a s) :
    ∃ p : α → (ℝ →ᵇ B), Continuous p ∧ ∀ a s, p a s = f a s := by
  let C : C(α × Icc L U, B) := ⟨_, hC⟩
  let Q : C(ℝ, Icc L U) := ⟨projIcc L U hLU, continuous_projIcc⟩
  let E := ContinuousMap.isometryEquivBoundedOfCompact (Icc L U) B
  let P : α → ℝ →ᵇ B := fun a ↦ (E (C.curry a)).compContinuous Q
  refine ⟨P, (BoundedContinuousFunction.continuous_compContinuous Q).comp
    (E.isometry.continuous.comp C.curry.continuous), ?_⟩
  intro a s
  exact hf a s

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_continuous_boundedProfile_of_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.exists_continuous_boundedProfile_of_clamp
