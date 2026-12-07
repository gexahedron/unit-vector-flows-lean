module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Restrict the original cylindrical source gauge to the final long
ray without reselecting any projector or Sobolev equivalence. -/

@[expose] public noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false

variable {E α β : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace α] [TopologicalSpace β] {P : α → Bool → ℝ → Submodule ℝ E}

/-- A continuous reparametrization (in particular, inclusion of a
shorter long ray) transports the actual selected gauge, keeping all
six of its physical coefficient fields literally. -/
def ContinuousWeightedSourceGaugeFamily.pullbackParameters
    (f : β → α) (hf : Continuous f) (b₀ : β)
    (Q : ContinuousWeightedSourceGaugeFamily P (f b₀)) :
    ContinuousWeightedSourceGaugeFamily (fun p ↦ P (f p)) b₀ := by
  let U := f ⁻¹' Q.neighborhood
  let i (p : U) : Q.neighborhood := ⟨f p.val,p.property⟩
  have hi : Continuous i := (hf.comp continuous_subtype_val).subtype_mk _
  exact {
    neighborhood := U
    isOpen_neighborhood := Q.isOpen_neighborhood.preimage hf
    base_mem := Q.base_mem
    gauge := fun p ↦ Q.gauge (i p)
    forwardField := fun p ↦ Q.forwardField (i p)
    longitudinalField := fun p ↦ Q.longitudinalField (i p)
    transverseField := fun p ↦ Q.transverseField (i p)
    inverseField := fun p ↦ Q.inverseField (i p)
    inverseLongitudinalField := fun p ↦ Q.inverseLongitudinalField (i p)
    inverseTransverseField := fun p ↦ Q.inverseTransverseField (i p)
    continuous_forward := Q.continuous_forward.comp hi
    continuous_longitudinal := Q.continuous_longitudinal.comp hi
    continuous_transverse := Q.continuous_transverse.comp hi
    continuous_inverse := Q.continuous_inverse.comp hi
    continuous_inverseLongitudinal := Q.continuous_inverseLongitudinal.comp hi
    continuous_inverseTransverse := Q.continuous_inverseTransverse.comp hi
    forward_apply := fun p ↦ Q.forward_apply (i p)
    longitudinal_apply := fun p ↦ Q.longitudinal_apply (i p)
    transverse_apply := fun p ↦ Q.transverse_apply (i p)
    inverse_apply := fun p ↦ Q.inverse_apply (i p)
    inverseLongitudinal_apply := fun p ↦ Q.inverseLongitudinal_apply (i p)
    inverseTransverse_apply := fun p ↦ Q.inverseTransverse_apply (i p)
    base_forward := Q.base_forward }

omit [CompleteSpace E] in
/-- The selected original weighted gauge is literally pulled back, so
its original source equivalence commutes with the long-ray restriction. -/
theorem ContinuousWeightedSourceGaugeFamily.pullbackParameters_gauge
    (f : β → α) (hf : Continuous f) (b₀ : β)
    (Q : ContinuousWeightedSourceGaugeFamily P (f b₀))
    (p : (Q.pullbackParameters f hf b₀).neighborhood) :
    (Q.pullbackParameters f hf b₀).gauge p = Q.gauge ⟨f p.val, p.property⟩ :=
  rfl

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

/-- info: 'JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge.ContinuousWeightedSourceGaugeFamily.pullbackParameters_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge.ContinuousWeightedSourceGaugeFamily.pullbackParameters_gauge
