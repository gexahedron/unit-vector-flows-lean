module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase

/-! The actual expected-one top-to-top unary string is the punctured real based phase. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryStrings HighUnary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

abbrev TopPhaseFibre (i : Fin 3) := {s : ℝ // s ≠ axisA i}

abbrev TopStringFibre := Σ n : ℕ, {a : String 3 3 n // a.expectedDimension = 1}

/-- The top unstable flag is exactly the nonzero top pivot of the actual
based disc's other marked evaluation. -/
theorem upperOrbit_output_unstable_top_iff (i : Fin 3) (s : ℝ) :
    (upperOrbit i s).eval 0 ∈ (Φ).unstableSet p₃ ↔ s ≠ axisA i := by
  rw [trineAdaptive_same_unstable, trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff,
    upperOrbit_interior]
  have hh : ∀ k : Fin 4, ¬ (3 : Fin 4) < k := by decide
  simp only [hh, false_implies, implies_true, and_true, upperPoint, mk_mem_affineOpen_iff,
    upperVector_coords]
  exact sub_ne_zero

/-- The unique excluded finite phase lands on the actual degree-two
unstable flag, so its exterior ray has the next critical point instead. -/
theorem upperOrbit_exception_unstable_two (i : Fin 3) :
    (upperOrbit i (axisA i)).eval 0 ∈ (Φ).unstableSet p₂ := by
  rw [trineAdaptive_same_unstable, trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff,
    upperOrbit_interior]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [upperPoint, mk_mem_affineOpen_iff, upperVector_coords]
    exact axisB_ne_zero i
  · have h : k = 3 := by omega
    subst k
    rw [upperPoint, mk_mem_affineOpen_iff, upperVector_coords]
    simp

private def stringOfTopPhase (a : Σ i : Fin 3, TopPhaseFibre i) : String 3 3 0 where
  disc _ := upperOrbit a.1 a.2.val
  duration := Fin.elim0
  attachment j := j.elim0
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 ((upperOrbit_output_unstable_top_iff a.1 a.2.val).2 a.2.property))
  input := by
    have he : (upperOrbit a.1 a.2.val).eval 1 = p₃ := upperOrbit_exterior a.1 a.2.val
    rw [he]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (critical_ray 3 atTop)

private theorem stringOfTopPhase_class (a : Σ i : Fin 3, TopPhaseFibre i) :
    (stringOfTopPhase a).relClass = trineDiagonalBasis a.1 := by
  rw [String.relClass, Fin.sum_univ_one]
  exact upperOrbit_class _ _

private def fromTopPhase (a : Σ i : Fin 3, TopPhaseFibre i) : TopStringFibre :=
  ⟨0, stringOfTopPhase a, by
    rw [String.expectedDimension_eq, stringOfTopPhase_class, trineRelativeMaslov_diagonalBasis]
    norm_num⟩

private theorem fromTopPhase_bijective : Bijective fromTopPhase := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have hs := eq_of_heq (Sigma.ext_iff.mp h).2
    have he := congrArg (fun x : {s : String 3 3 0 // s.expectedDimension = 1} ↦ x.val.disc 0) hs
    have he' : upperOrbit a.1 a.2.val = upperOrbit b.1 b.2.val := he
    have hc := congrArg MarkedOrbit.relClass he'
    rw [upperOrbit_class, upperOrbit_class] at hc
    have hj := trineDiagonalBasis.injective hc
    obtain ⟨i, r, hr⟩ := a
    obtain ⟨j, s, hs⟩ := b
    change i = j at hj
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (upperOrbit_injective i he'))
  · rintro ⟨n, a, ha⟩
    have hd := a.expectedDimension_eq
    rw [ha] at hd
    change (1 : ℤ) = 3 + trineRelativeMaslov a.relClass - 3 - 1 at hd
    have hμ : trineRelativeMaslov a.relClass = 2 := by linarith only [hd]
    have hn := a.two_mul_length_le_maslov
    rw [hμ] at hn
    have hN : n = 0 := by omega
    subst n
    rw [String.relClass, Fin.sum_univ_one] at hμ
    have heTop : (a.disc 0).eval 1 = p₃ := by
      apply input_start_eq_top
      apply (trineAdaptive_same_stable 3 _).1
      exact Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Ici
        a.input (Ici_mem_atTop 0))
    obtain ⟨i, s, hs⟩ := upperOrbit_exhaustive (a.disc 0) hμ heTop
    have hu : (upperOrbit i s).eval 0 ∈ (Φ).unstableSet p₃ := by
      rw [hs]
      exact Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Iic
        a.output (Iic_mem_atBot 0))
    let b : TopPhaseFibre i := ⟨s, (upperOrbit_output_unstable_top_iff i s).1 hu⟩
    refine ⟨⟨i, b⟩, congrArg (Sigma.mk 0) (Subtype.ext ?_)⟩
    apply String.eq_of_discs_durations
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact hs
    · exact funext fun j ↦ j.elim0

/-- Every actual expected-one top slot string has this unique phase, and the
inverse builds both original half-ray solutions using the new complete field. -/
def topInteriorStringEquiv : (Σ i : Fin 3, TopPhaseFibre i) ≃ TopStringFibre :=
  Equiv.ofBijective fromTopPhase fromTopPhase_bijective

theorem topInteriorStringEquiv_class (a : Σ i : Fin 3, TopPhaseFibre i) :
    (topInteriorStringEquiv a).2.val.relClass = trineDiagonalBasis a.1 :=
  stringOfTopPhase_class a

theorem topInteriorStringEquiv_disc (a : Σ i : Fin 3, TopPhaseFibre i) :
    (topInteriorStringEquiv a).2.val.disc 0 = upperOrbit a.1 a.2.val := by
  unfold topInteriorStringEquiv
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
