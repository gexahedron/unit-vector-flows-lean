module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSliceInverseContinuity

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the **original chosen** right inverse after transport.
The augmented inverse only proves continuity: uniqueness of an inverse
with range exactly the physical phase kernel identifies its first
column with the original correction inverse at every nearby length.
The original uniform inverse bound remains available. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- A right inverse is unique once its prescribed exact kernel slice
is fixed. No closeness, coordinated operator construction, or finite
rank premise is required for this elementary comparison. -/
theorem cylindrical_phaseRightInverse_unique
    (D : X →L[ℝ] Y) (Λ : X →L[ℝ] Z) (Q R : Y →L[ℝ] X)
    (hD : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hR : D.comp R = ContinuousLinearMap.id ℝ Y)
    (hQ : Q.range = Λ.ker) (hRange : R.range = Λ.ker) :
    Q = R := by
  ext y
  have hp : R y ∈ Q.range := by
    rw [hQ,← hRange]
    exact ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := hp
  have h := congrArg D hz
  change D (Q z) = D (R y) at h
  have hQy : D (Q z) = z := DFunLike.congr_fun hD z
  have hRy : D (R y) = y := DFunLike.congr_fun hR y
  rw [hQy,hRy] at h
  change Q z = R y at hz
  exact h ▸ hz

/-- The selected inverse with its already-known range is strongly
continuous locally. The output is continuity of the supplied Sq,
not existence of a new slice family. -/
theorem exists_cylindrical_originalPhaseInverse_continuous
    {α : Type} [TopologicalSpace α]
    (D : α → X →L[ℝ] Y) (Λ : α → X →L[ℝ] Z) (Sq : α → Y →L[ℝ] X) (a₀ : α)
    (hAug : Continuous (fun p ↦ (D p).prod (Λ p)))
    (hD : ∀ p, (D p).comp (Sq p) = ContinuousLinearMap.id ℝ Y)
    (hR : ∀ p, (Sq p).range = (Λ p).ker) (hPhase : Surjective (Λ a₀)) :
    ∃ (V : Set α), IsOpen V ∧ a₀ ∈ V ∧
      ∀ y, Continuous (fun p : V ↦ Sq p.val y) := by
  obtain ⟨V,hV,ha,_,Q,_,_,hContinuous,hQ⟩ :=
    exists_cylindrical_continuous_phaseRightInverse D Λ a₀ hAug (Sq a₀) (hD a₀) (hR a₀) hPhase
  refine ⟨V,hV,ha,fun y ↦ (hContinuous y).congr ?_⟩
  intro p
  have h := cylindrical_phaseRightInverse_unique (D p.val) (Λ p.val) (Q p) (Sq p.val)
    (hQ p).1 (hD p.val) (hQ p).2.1 (hR p.val)
  exact congrArg (fun T : Y →L[ℝ] X ↦ T y) h

/-- Transfer the exact original inverse and range to its fixed source
gauge. T is the actual source equivalence of the selected plane
family. In particular transporting the current selected right inverse
has no new extension on directions outside the phase slice. -/
theorem cylindrical_transport_originalPhaseInverse
    {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    (T : X ≃L[ℝ] X') (D : X' →L[ℝ] Y) (Λ : X' →L[ℝ] Z) (Sq : Y →L[ℝ] X')
    (hSq : D.comp Sq = ContinuousLinearMap.id ℝ Y) (hRange : Sq.range = Λ.ker) :
    let D' := D.comp T.toContinuousLinearMap
    let Λ' := Λ.comp T.toContinuousLinearMap
    let Sq' := T.symm.toContinuousLinearMap.comp Sq
    D'.comp Sq' = ContinuousLinearMap.id ℝ Y ∧ Sq'.range = Λ'.ker := by
  intro D' Λ' Sq'
  constructor
  · ext v
    change D (T (T.symm (Sq v))) = v
    rw [T.apply_symm_apply]
    exact DFunLike.congr_fun hSq v
  · ext x
    constructor
    · rintro ⟨v,rfl⟩
      change Λ (T (T.symm (Sq v))) = 0
      rw [T.apply_symm_apply]
      have hm : Sq v ∈ Sq.range := ⟨v,rfl⟩
      rw [hRange] at hm
      exact hm
    · intro hx
      have h : T x ∈ Λ.ker := hx
      rw [← hRange] at h
      obtain ⟨v,hv⟩ := h
      refine ⟨v,?_⟩
      change T.symm (Sq v) = x
      change Sq v = T x at hv
      rw [hv,T.symm_apply_apply]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_phaseRightInverse_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_phaseRightInverse_unique

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalPhaseInverse_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalPhaseInverse_continuous

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_transport_originalPhaseInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_transport_originalPhaseInverse
