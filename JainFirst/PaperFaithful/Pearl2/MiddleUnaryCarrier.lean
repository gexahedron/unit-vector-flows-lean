module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnaryPhases
public import JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RoundMinimumMarkedVariation
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier

/-!
# The actual middle Maslov-two unary carrier

The two parameter pairs in each diagonal class enumerate the actual
marked disc orbits with both complete flow rays.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators Topology

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

open FirstUnaryCarrier FirstUnaryStrings FirstUnaryMorseBoundary MorseCarriers RoundUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)

private def basedOrbit (i : Fin 3) (b : Bool) :
    TriangleTwoMarkedFibre i (middleInput (inputCoordinate i b)) :=
  triangleTwoMarkedOrbit i _
    (secondMark (sourcePhase (sourceCoordinate i b)) (sourcePhase_ne_one _))

private def middleMarkedOrbit (i : Fin 3) (b : Bool) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i, swapOrbit (basedOrbit i b).val⟩, diagonal_ne_zero i⟩

private theorem middleMarkedOrbit_eval_input (i : Fin 3) (b : Bool) :
    (middleMarkedOrbit i b).eval 1 = middleInput (inputCoordinate i b) := by
  change DiscModuli.eval 1 (swapOrbit (basedOrbit i b).val) = _
  rw [swapOrbit_eval]
  exact (basedOrbit i b).property

private theorem middleMarkedOrbit_eval_output (i : Fin 3) (b : Bool) :
    (middleMarkedOrbit i b).eval 0 =
      middleBoundary i (inputCoordinate i b) (sourceCoordinate i b) := by
  change DiscModuli.eval 0 (swapOrbit (basedOrbit i b).val) = _
  rw [swapOrbit_eval]
  change DiscModuli.eval 1 (basedOrbit i b).val = _
  rw [secondEvaluation_eq_based, basedOrbit, triangleTwoMarkedFibreEquiv_orbit]
  rfl

private theorem middleMarkedOrbit_exhaustive (a : MarkedOrbit)
    (hμ : trineRelativeMaslov a.relClass = 2)
    (hin : a.eval 1 ∈ (Φ).stableSet p₂) (hout : a.eval 0 ∈ (Φ).unstableSet p₁) :
    ∃ (i : Fin 3) (b : Bool), middleMarkedOrbit i b = a := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis i := a.representative.class_eq.symm.trans hi
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis i at hB
  subst B
  change DiscModuli.eval 1 q ∈ (Φ).stableSet p₂ at hin
  obtain ⟨u, hu⟩ := (middleInput_stable_iff _).1 hin
  let v : TriangleTwoMarkedFibre i (middleInput u) := ⟨swapOrbit q, by
    rw [swapOrbit_eval]
    exact hu.symm⟩
  let w := triangleTwoMarkedFibreEquiv i (middleInput u) v
  obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have he := secondEvaluation_eq_based i (middleInput u) v
  change DiscModuli.eval 1 (swapOrbit q) = basedBoundary i (middleInput u) w.val at he
  rw [swapOrbit_eval, ← hr] at he
  change DiscModuli.eval 0 q = middleBoundary i u r at he
  change DiscModuli.eval 0 q ∈ (Φ).unstableSet p₁ at hout
  obtain ⟨b, hU, hR⟩ := (middleBoundary_phases i u r).1 (he ▸ hout)
  subst u
  subst r
  have hv : v = basedOrbit i b := by
    apply (triangleTwoMarkedFibreEquiv i _).injective
    rw [basedOrbit, triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext hr.symm
  have hq : swapOrbit q = (basedOrbit i b).val := congrArg Subtype.val hv
  refine ⟨i, b, ?_⟩
  apply Subtype.ext
  apply congrArg (Sigma.mk (trineDiagonalBasis i))
  rw [← hq, swapOrbit_twice]

private def middleString (i : Fin 3) (b : Bool) : RoundUnary.String 2 1 0 where
  disc _ := middleMarkedOrbit i b
  duration := Fin.elim0
  attachment j := Fin.elim0 j
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (by
      rw [middleMarkedOrbit_eval_output]
      exact middleBoundary_at i b))
  input := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0)
    (Flow.mem_stableSet.1 (by
      rw [middleMarkedOrbit_eval_input]
      exact (middleInput_stable_iff _).2 ⟨_, rfl⟩))

private theorem middleString_class (i : Fin 3) (b : Bool) :
    (middleString i b).relClass = trineDiagonalBasis i := by
  change (∑ _ : Fin 1, trineDiagonalBasis i) = trineDiagonalBasis i
  rw [Fin.sum_univ_one]

/-- An individual actual middle unary operation from its class and branch. -/
def rigidMiddle (i : Fin 3) (b : Bool) : RigidFibre 2 1 :=
  ⟨0, middleString i b, by
    rw [RoundUnary.String.expectedDimension_eq, middleString_class, trineRelativeMaslov_diagonalBasis]
    decide⟩

private theorem rigidMiddle_surjective :
    Surjective (fun j : Fin 3 × Bool ↦ rigidMiddle j.1 j.2) := by
  rintro ⟨n, a, ha⟩
  have hμ : trineRelativeMaslov a.relClass = 2 := by
    rw [RoundUnary.String.expectedDimension_eq] at ha
    change (1 : ℤ) + trineRelativeMaslov a.relClass - 2 - 1 = 0 at ha
    linarith only [ha]
  have hn := a.internal_count_eq_zero hμ
  subst n
  have hClass : trineRelativeMaslov (a.disc 0).relClass = 2 := by
    change trineRelativeMaslov (∑ j : Fin 1, (a.disc j).relClass) = 2 at hμ
    rwa [Fin.sum_univ_one] at hμ
  have hin : (a.disc 0).eval 1 ∈ (Φ).stableSet p₂ :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici a.input (Ici_mem_atTop 0))
  have hout : (a.disc 0).eval 0 ∈ (Φ).unstableSet p₁ :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic a.output (Iic_mem_atBot 0))
  obtain ⟨i, b, hi⟩ := middleMarkedOrbit_exhaustive (a.disc 0) hClass hin hout
  refine ⟨⟨i, b⟩, ?_⟩
  have hd : (middleString i b).disc = a.disc := funext fun j ↦ by
    change Fin 1 at j
    rw [Fin.eq_zero j]
    exact hi
  have ht : (middleString i b).duration = a.duration := funext fun j ↦ j.elim0
  exact congrArg (Sigma.mk 0) (Subtype.ext (string_eq_of_disc_duration _ _ hd ht))

private theorem rigidMiddle_injective :
    Injective (fun j : Fin 3 × Bool ↦ rigidMiddle j.1 j.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hB := congrArg (fun a : RigidFibre 2 1 ↦ a.2.val.relClass) h
  change (middleString i b).relClass = (middleString j c).relClass at hB
  rw [middleString_class, middleString_class] at hB
  have he := trineDiagonalBasis.injective hB
  subst j
  have hq := congrArg (fun a : RigidFibre 2 1 ↦ (a.2.val.disc 0).eval 1) h
  change (middleMarkedOrbit i b).eval 1 = (middleMarkedOrbit i c).eval 1 at hq
  rw [middleMarkedOrbit_eval_input, middleMarkedOrbit_eval_input] at hq
  exact Prod.ext rfl (inputCoordinate_injective i (middleInput_injective hq))

/-- The exact actual middle positive unary fibre with its two branches in
each integral diagonal class. -/
def rigidMiddleEquiv : Fin 3 × Bool ≃ RigidFibre 2 1 :=
  Equiv.ofBijective _ ⟨rigidMiddle_injective, rigidMiddle_surjective⟩

theorem rigidMiddleEquiv_class (j : Fin 3 × Bool) :
    (rigidMiddleEquiv j).2.val.relClass = trineDiagonalBasis j.1 :=
  middleString_class j.1 j.2

theorem rigidMiddle_card : Nat.card (RigidFibre 2 1) = 6 :=
  (Nat.card_congr rigidMiddleEquiv.symm).trans (by simp)

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
