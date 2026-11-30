module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse

/-!
# The actual input and output flags of the middle unary operation

The stable cell of degree two is a projective affine line. Normalizing
the input mark at a point of that line gives the physical quaternion
product representation of the other boundary evaluation.
-/

public noncomputable section

open Complex Function Matrix Metric Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

open Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "Ψ" => rp3SymmetricField_adapted.flow
local notation "p₁" => trineShearMorsePoint (1 : Fin 4)
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)

@[expose] def inputVector (u : ℝ) : Fin 4 → ℝ := ![0, -(1 + u), 1, u]

theorem inputVector_ne_zero (u : ℝ) : inputVector u ≠ 0 := by
  intro h
  have he := congrFun h (2 : Fin 4)
  norm_num [inputVector] at he

private def coordinateVector (u : ℝ) : Fin 4 → ℝ := ![0, 0, 1, u]

private theorem coordinateVector_ne_zero (u : ℝ) : coordinateVector u ≠ 0 := by
  intro h
  have he := congrFun h (2 : Fin 4)
  norm_num [coordinateVector] at he

private theorem shear_inputVector (u : ℝ) : shear (inputVector u) = coordinateVector u := by
  ext j
  fin_cases j <;> norm_num [shear, inputVector, coordinateVector]

private def inputLine (u : ℝ) : ℙ ℝ (Fin 4 → ℝ) :=
  Projectivization.mk ℝ (coordinateVector u) (coordinateVector_ne_zero u)

@[expose] def middleInput (u : ℝ) : TrineLevel :=
  projectiveTrineHomeomorph (Projectivization.mk ℝ (inputVector u) (inputVector_ne_zero u))

private theorem middleInput_mk (u : ℝ) :
    projectiveTrineHomeomorph.symm (middleInput u) =
      Projectivization.mk ℝ (inputVector u) (inputVector_ne_zero u) := by
  rw [middleInput, Homeomorph.symm_apply_apply]

private theorem middleInput_line (u : ℝ) : trineShearCoordinates (middleInput u) = inputLine u := by
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (middleInput u)) = _
  rw [middleInput_mk]
  simp [inputLine, shearDiffeomorph, coe_mapDiffeomorph, map_mk, shear_inputVector]

private theorem inputLine_stable (u : ℝ) : inputLine u ∈ (Ψ).stableSet (coordinateLine 2) := by
  rw [rp3SymmetricField_mem_stableSet_iff]
  refine ⟨(mk_mem_affineOpen_iff 2 _ _).2 (by norm_num [coordinateVector]), fun j hj hm ↦ ?_⟩
  have hc := (mk_mem_affineOpen_iff j _ _).1 hm
  have h' : j = 0 ∨ j = 1 := by omega
  rcases h' with rfl | rfl <;> norm_num [coordinateVector] at hc

private theorem inputLine_exhaustive {q : ℙ ℝ (Fin 4 → ℝ)}
    (h : q ∈ (Ψ).stableSet (coordinateLine 2)) : ∃ u : ℝ, inputLine u = q := by
  have hc := (rp3SymmetricField_mem_stableSet_iff _ _).1 h
  induction q using Projectivization.ind with
  | h v hv =>
    have h2 := (mk_mem_affineOpen_iff 2 v hv).1 hc.1
    have h0 : v 0 = 0 := not_not.mp
      (fun hv0 ↦ hc.2 0 (by decide) ((mk_mem_affineOpen_iff 0 v hv).2 hv0))
    have h1 : v 1 = 0 := not_not.mp
      (fun hv1 ↦ hc.2 1 (by decide) ((mk_mem_affineOpen_iff 1 v hv).2 hv1))
    refine ⟨v 3 / v 2, ?_⟩
    change Projectivization.mk ℝ _ _ = Projectivization.mk ℝ v hv
    symm
    rw [mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    ext k
    fin_cases k <;> simp [coordinateVector, h0, h1]
    field_simp

/-- The actual upper input cell consists of precisely the displayed affine line. -/
theorem middleInput_stable_iff (q : TrineLevel) :
    q ∈ (Φ).stableSet p₂ ↔ ∃ u : ℝ, middleInput u = q := by
  rw [FirstUnaryBreaks.stable_iff_projective]
  change trineShearCoordinates q ∈ (Ψ).stableSet (coordinateLine 2) ↔ _
  constructor
  · intro h
    obtain ⟨u, hu⟩ := inputLine_exhaustive h
    exact ⟨u, trineShearCoordinates.injective ((middleInput_line u).trans hu)⟩
  · rintro ⟨u, rfl⟩
    rw [middleInput_line]
    exact inputLine_stable u

theorem middleInput_injective : Injective middleInput := by
  intro u v h
  have he := congrArg trineShearCoordinates h
  rw [middleInput_line, middleInput_line] at he
  change Projectivization.mk ℝ _ _ = Projectivization.mk ℝ _ _ at he
  rw [mk_eq_mk_iff'] at he
  obtain ⟨t, ht⟩ := he
  have ht1 : t = 1 := by simpa [coordinateVector] using congrFun ht (2 : Fin 4)
  simpa [coordinateVector, ht1] using (congrFun ht (3 : Fin 4)).symm

@[expose] def outputVector (i : Fin 3) (u r : ℝ) : Fin 4 → ℝ :=
  quaternionProduct (inputVector u) (phaseVector i r)

theorem outputVector_ne_zero (i : Fin 3) (u r : ℝ) : outputVector i u r ≠ 0 :=
  quaternionProduct_ne_zero (inputVector_ne_zero u) (phaseVector_ne_zero i r)

@[expose] def middleBoundary (i : Fin 3) (u r : ℝ) : TrineLevel :=
  TopUnary.basedBoundary i (middleInput u) (sourcePhase r)

theorem middleBoundary_mk (i : Fin 3) (u r : ℝ) :
    projectiveTrineHomeomorph.symm (middleBoundary i u r) =
      Projectivization.mk ℝ (outputVector i u r) (outputVector_ne_zero i u r) := by
  apply projectiveRotationHomeomorph.injective
  rw [projectiveRotation_trineInverse, middleBoundary, TopUnary.basedBoundary_frame]
  rw [← projectiveRotation_trineInverse (middleInput u),
    ← projectiveRotation_trineInverse (axialBoundary i (sourcePhase r)),
    middleInput_mk, axial_sourcePhase_projective]
  exact (projectiveRotation_mul _ _ (inputVector_ne_zero u) (phaseVector_ne_zero i r)).symm

private theorem unstable_one_projective {q : TrineLevel} (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (hq : projectiveTrineHomeomorph.symm q = Projectivization.mk ℝ v hv) :
    q ∈ (Φ).unstableSet p₁ ↔ v 2 = 0 ∧ v 3 = 0 ∧ v 1 ≠ 0 := by
  rw [TopUnary.trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff]
  change shearDiffeomorph (projectiveTrineHomeomorph.symm q) ∈ affineOpen 1 ∧
    (∀ j : Fin 4, 1 < j → shearDiffeomorph (projectiveTrineHomeomorph.symm q) ∉ affineOpen j) ↔ _
  rw [hq]
  simp only [shearDiffeomorph, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff, not_not]
  change v 1 + v 2 + v 3 ≠ 0 ∧
    (∀ j : Fin 4, 1 < j → shear v j = 0) ↔ _
  constructor
  · rintro ⟨hv1, h⟩
    have hv2 : v 2 = 0 := h 2 (by decide)
    have hv3 : v 3 = 0 := h 3 (by decide)
    exact ⟨hv2, hv3, by simpa [hv2, hv3] using hv1⟩
  · rintro ⟨hv2, hv3, hv1⟩
    refine ⟨by simpa [hv2, hv3] using hv1, fun j hj ↦ ?_⟩
    have h' : j = 2 ∨ j = 3 := by omega
    rcases h' with rfl | rfl
    · exact hv2
    · exact hv3

theorem outputVector_coords (i : Fin 3) (u r : ℝ) :
    outputVector i u r 2 = r + (1 + u) * axisB i ∧
    outputVector i u r 3 = u * r - (1 + u) * axisA i ∧
    outputVector i u r 1 = axisB i - u * axisA i - (1 + u) * r := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [outputVector, quaternionProduct, inputVector, phaseVector] <;> ring

/-- The exact geometric output flag has two equations and one open
pivot condition in the true physical parameters. -/
theorem middleBoundary_unstable_iff (i : Fin 3) (u r : ℝ) :
    middleBoundary i u r ∈ (Φ).unstableSet p₁ ↔
      r + (1 + u) * axisB i = 0 ∧
      u * r - (1 + u) * axisA i = 0 ∧
      axisB i - u * axisA i - (1 + u) * r ≠ 0 := by
  rw [unstable_one_projective _ _ (middleBoundary_mk i u r),
    (outputVector_coords i u r).1, (outputVector_coords i u r).2.1, (outputVector_coords i u r).2.2]

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
