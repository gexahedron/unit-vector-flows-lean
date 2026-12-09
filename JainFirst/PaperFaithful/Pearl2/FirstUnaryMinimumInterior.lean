module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-!
# The actual minimum-to-minimum marked interior

Over a diagonal class the unstable minimum fixes the first evaluation.
The exhaustive two-marked disc quotient then identifies the full actual
one-disc interior with the source circle minus the two excluded marks.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

open FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

namespace MinimumRaw

theorem eval_first {i : Fin 3} (u : MinimumRaw i) :
    markedEval u.disc 0 = Incidence.axialBasePoint := by
  have h : markedEval u.disc 0 ∈ (Φ).unstableSet p₀ :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic u.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff, trineShearMorsePoint_zero] at h
  exact h

theorem eval_second_stable {i : Fin 3} (u : MinimumRaw i) :
    markedEval u.disc 1 ∈ (Φ).stableSet p₀ :=
  Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Ici u.input (Ici_mem_atTop 0))

/-- Only the original disc automorphisms act. Complete-flow uniqueness fixes both half-rays. -/
@[expose] def reparametrization (i : Fin 3) : Setoid (MinimumRaw i) :=
  (MarkedDisc.reparametrization (L := triangle) triangleProductStructure 2
    (trineDiagonalBasis i)).comap MinimumRaw.disc

theorem reparametrization_iff {i : Fin 3} (u v : MinimumRaw i) :
    reparametrization i u v ↔ u.disc.Reparametrized v.disc ∧
      u.output.curve = v.output.curve ∧ u.input.curve = v.input.curve := by
  change u.disc.Reparametrized v.disc ↔ _
  refine ⟨fun h ↦ ⟨h, ?_, ?_⟩, And.left⟩
  · exact Raw.ray_curve_eq_of_node_eq (Raw.eval_eq_of_reparametrized h 0) isPreconnected_Iic
      u.output v.output
  · exact Raw.ray_curve_eq_of_node_eq (Raw.eval_eq_of_reparametrized h 1) isPreconnected_Ici
      u.input v.input

end MinimumRaw

abbrev MinimumFibre (i : Fin 3) := Quotient (MinimumRaw.reparametrization i)

@[expose] def MinimumRaw.markedOrbit {i : Fin 3} (u : MinimumRaw i) :
    TriangleTwoMarkedFibre i Incidence.axialBasePoint :=
  ⟨Quotient.mk _ u.disc, u.eval_first⟩

@[expose] def MinimumRaw.phase {i : Fin 3} (u : MinimumRaw i) : MinimumPhase := by
  let m := triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint u.markedOrbit
  refine ⟨m.val, fun h ↦ m.property (Subtype.ext ?_), ?_⟩
  · exact (congrArg (fun w : Circle ↦ (w : ℂ)) h).trans firstMark_value.symm
  · apply (axial_stable_minimum_iff i m.val).1
    rw [← Incidence.triangleTwoMarked_secondEvaluation_eq_axial i u.markedOrbit]
    exact u.eval_second_stable

/-- The whole actual classwise one-disc quotient is exhausted by the normalized phases. -/
@[expose] def minimumFibreEquivPhase (i : Fin 3) : MinimumFibre i ≃ MinimumPhase where
  toFun := Quotient.lift MinimumRaw.phase (by
    intro a b h
    have he : a.markedOrbit = b.markedOrbit := Subtype.ext (Quotient.sound h)
    exact Subtype.ext (congrArg (fun q ↦ (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint q).val) he))
  invFun w := Quotient.mk _ (fromPhase i w)
  left_inv := by
    intro a
    refine Quotient.inductionOn a ?_
    intro u
    apply Quotient.sound
    simp only [Quotient.lift_mk]
    change (phaseDisc i u.phase.val u.phase.property.1).Reparametrized u.disc
    apply @Quotient.exact _ (MarkedDisc.reparametrization (L := triangle)
      triangleProductStructure 2 (trineDiagonalBasis i))
    change (triangleTwoMarkedOrbit i Incidence.axialBasePoint
      (secondMark u.phase.val u.phase.property.1)).val = u.markedOrbit.val
    apply congrArg Subtype.val
    apply (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint).injective
    rw [triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext rfl
  right_inv := by
    intro w
    apply Subtype.ext
    simp only [Quotient.lift_mk]
    change (triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint
      (triangleTwoMarkedOrbit i Incidence.axialBasePoint (secondMark w.val w.property.1))).val = w.val
    rw [triangleTwoMarkedFibreEquiv_orbit]
    rfl

/-- The inverse uses the actual normalized holomorphic map with both complete-flow rays. -/
theorem minimumFibreEquivPhase_symm_apply (i : Fin 3) (w : MinimumPhase) :
    (minimumFibreEquivPhase i).symm w = Quotient.mk _ (fromPhase i w) := rfl

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
