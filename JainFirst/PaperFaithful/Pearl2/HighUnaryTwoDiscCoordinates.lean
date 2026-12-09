module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
public import JainFirst.PaperFaithful.Pearl2.RoundUnarySupport
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.RoundMinimumMarkedVariation
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse

/-!
# The exact two-disc matching problem from top to minimum

The two genuine Maslov-two beads have explicit endpoint curves. Their
remaining attachment is the actual chosen projective Morse flow between
these curves, with the original positive time retained.
-/

public noncomputable section

open Filter Function Matrix Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.HighUnary

open FirstUnaryCarrier FirstUnaryMorseBoundary FirstUnaryStrings
open Incidence MiddleUnary MorseCarriers RoundUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "Ψ" => rp3SymmetricField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

@[expose] def lowerVector (i : Fin 3) (r : ℝ) : Fin 4 → ℝ := shear (phaseVector i r)

def upperVector (j : Fin 3) (s : ℝ) : Fin 4 → ℝ :=
  shear (quaternionProduct topVector (phaseVector j s))

private theorem lowerVector_ne_zero (i : Fin 3) (r : ℝ) : lowerVector i r ≠ 0 :=
  shear.map_ne_zero_iff.mpr (phaseVector_ne_zero i r)

private theorem upperVector_ne_zero (j : Fin 3) (s : ℝ) : upperVector j s ≠ 0 :=
  shear.map_ne_zero_iff.mpr (quaternionProduct_ne_zero topVector_ne_zero (phaseVector_ne_zero j s))

def lowerPoint (i : Fin 3) (r : ℝ) : ℙ ℝ (Fin 4 → ℝ) :=
  Projectivization.mk ℝ (lowerVector i r) (lowerVector_ne_zero i r)

def upperPoint (j : Fin 3) (s : ℝ) : ℙ ℝ (Fin 4 → ℝ) :=
  Projectivization.mk ℝ (upperVector j s) (upperVector_ne_zero j s)

theorem lowerVector_coords (i : Fin 3) (r : ℝ) :
    lowerVector i r = ![r, axisA i + axisB i, axisA i, axisB i] := by
  ext k
  fin_cases k <;> simp [lowerVector, shear, phaseVector]

theorem upperVector_coords (j : Fin 3) (s : ℝ) :
    upperVector j s = ![-axisB j, axisB j - 2 * axisA j, axisB j, s - axisA j] := by
  ext k
  fin_cases k <;> simp [upperVector, shear, quaternionProduct, topVector, phaseVector] <;> ring

private theorem basedTop_projective (j : Fin 3) (s : ℝ) :
    projectiveTrineHomeomorph.symm (basedBoundary j p₃ (sourcePhase s)) =
      Projectivization.mk ℝ (quaternionProduct topVector (phaseVector j s))
        (quaternionProduct_ne_zero topVector_ne_zero (phaseVector_ne_zero j s)) := by
  apply projectiveRotationHomeomorph.injective
  rw [projectiveRotation_trineInverse, basedBoundary_frame]
  rw [← projectiveRotation_trineInverse p₃,
    ← projectiveRotation_trineInverse (axialBoundary j (sourcePhase s)),
    topPoint_projective, axial_sourcePhase_projective]
  exact (projectiveRotation_mul _ _ topVector_ne_zero (phaseVector_ne_zero j s)).symm

private theorem lowerEndpoint_coordinates (a : MarkedOrbit)
    (hμ : trineRelativeMaslov a.relClass = 2) (hmin : a.eval 0 = p₀) :
    ∃ (i : Fin 3) (r : ℝ), a.relClass = trineDiagonalBasis i ∧
      trineShearCoordinates (a.eval 1) = lowerPoint i r := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis i := a.representative.class_eq.symm.trans hi
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis i at hB
  subst B
  let v : TriangleTwoMarkedFibre i Incidence.axialBasePoint :=
    ⟨q, hmin.trans trineShearMorsePoint_zero⟩
  let w := triangleTwoMarkedFibreEquiv i Incidence.axialBasePoint v
  obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have he := triangleTwoMarked_secondEvaluation_eq_axial i v
  change DiscModuli.eval 1 q = axialBoundary i w.val at he
  rw [← hr] at he
  refine ⟨i, r, rfl, ?_⟩
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (DiscModuli.eval 1 q)) = _
  rw [he, axial_sourcePhase_projective]
  simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk, lowerPoint, lowerVector]

private theorem upperEndpoint_coordinates (a : MarkedOrbit)
    (hμ : trineRelativeMaslov a.relClass = 2) (htop : a.eval 1 = p₃) :
    ∃ (j : Fin 3) (s : ℝ), a.relClass = trineDiagonalBasis j ∧
      trineShearCoordinates (a.eval 0) = upperPoint j s := by
  obtain ⟨j, hj⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis j := a.representative.class_eq.symm.trans hj
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis j at hB
  subst B
  let v : TriangleTwoMarkedFibre j p₃ := ⟨swapOrbit q, by
    rw [swapOrbit_eval]
    exact htop⟩
  let w := triangleTwoMarkedFibreEquiv j p₃ v
  obtain ⟨s, hs⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have he := secondEvaluation_eq_based j p₃ v
  change DiscModuli.eval 1 (swapOrbit q) = basedBoundary j p₃ w.val at he
  rw [swapOrbit_eval, ← hs] at he
  change DiscModuli.eval 0 q = basedBoundary j p₃ (sourcePhase s) at he
  refine ⟨j, s, rfl, ?_⟩
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (DiscModuli.eval 0 q)) = _
  rw [he, basedTop_projective]
  simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk, upperPoint, upperVector]

/-- An actual expected-rigid two-disc string has these physical endpoint
coordinates and satisfies the displayed actual projective-flow equality. -/
theorem high_two_disc_coordinates (a : RoundUnary.String 3 0 1) (ha : a.expectedDimension = 0) :
    ∃ (i j : Fin 3) (r s : ℝ),
      (a.disc 0).relClass = trineDiagonalBasis i ∧
      (a.disc 1).relClass = trineDiagonalBasis j ∧
      Ψ (a.duration 0).val (lowerPoint i r) = upperPoint j s := by
  have hm : (a.disc 0).eval 0 ∈ (Φ).unstableSet p₀ :=
    Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Iic a.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff] at hm
  have ht : (a.disc 1).eval 1 ∈ (Φ).stableSet p₃ :=
    Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
      isPreconnected_Ici a.input (Ici_mem_atTop 0))
  obtain ⟨i, r, hi, hlow⟩ := lowerEndpoint_coordinates (a.disc 0)
    (two_disc_rigid_components a ha 0) hm
  obtain ⟨j, s, hj, hupp⟩ := upperEndpoint_coordinates (a.disc 1)
    (two_disc_rigid_components a ha 1) (input_start_eq_top ht)
  have h := a.attachment 0
  change Φ (a.duration 0).val ((a.disc 0).eval 1) = (a.disc 1).eval 0 at h
  have he := congrArg trineShearCoordinates h
  rw [projective_flow, hlow, hupp] at he
  exact ⟨i, j, r, s, hi, hj, he⟩

end JainFirst.PaperFaithful.Pearl2.HighUnary
