module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! The complete selected unary counts in the paper's exact operation interface. -/

public noncomputable section

open Function TauCeti
open JainFirst.Floer
open scoped BigOperators Classical ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- The actual ordered list of discs in the literal selected unary slot. -/
def selectedUnaryDiscs (D : Family) (i z : Fin 4)
    (a : (withMinimumCollisions D).moduli 1 ![i] z) : List TrineDisc :=
  withAdaptivePureUnaryDiscs D (fun _ _ _ _ ↦ []) 1 ![i] z ((unaryEquiv D ![i] z).symm a)

theorem selectedUnaryDiscClassAccounting (D : Family) (i z : Fin 4)
    (a : (withMinimumCollisions D).moduli 1 ![i] z) :
    (withMinimumCollisions D).relClass 1 ![i] z a =
      ∑ j : Fin (selectedUnaryDiscs D i z a).length,
        ((selectedUnaryDiscs D i z a).get j).val.relClass := by
  obtain ⟨b, rfl⟩ := (unaryEquiv D ![i] z).surjective a
  rw [unaryEquiv_class]
  simp only [selectedUnaryDiscs]
  cases b
  · simp [withAdaptivePureUnary, withAdaptivePureUnaryDiscs]
  · exact String.relClass_eq_discs _

/-- The solution-level unary instance of the paper's rigid index assertion. -/
theorem selectedUnaryRigidIndex (D : Family) (i z : Fin 4)
    (a : (withMinimumCollisions D).moduli 1 ![i] z) :
    0 ≤ trineRelativeMaslov ((withMinimumCollisions D).relClass 1 ![i] z a) ∧
    (z.val : ℤ) + trineRelativeMaslov ((withMinimumCollisions D).relClass 1 ![i] z a) = i.val + 1 := by
  obtain ⟨b, rfl⟩ := (unaryEquiv D ![i] z).surjective a
  rw [unaryEquiv_class]
  cases b with
  | inl b =>
    have h : (i.val : ℤ) + 1 = z.val := by exact_mod_cast b.property
    simpa [withAdaptivePureUnary] using h.symm
  | inr b =>
    have h := unary_rigidIndex D ![i] z b
    exact ⟨le_trans (by norm_num) h.1, h.2⟩

/-- The empty-disc quotient in this same selector is the actual trajectory
slice of the adapted trine field. -/
def selectedUnary_eMorse (D : Family) (i z : Fin 4) (h : i.val + 1 = z.val) :
    {a : (withMinimumCollisions D).moduli 1 ![i] z //
      nonconstantTriangleDiscs (selectedUnaryDiscs D i z a) = []} ≃
      trineAdaptiveField_adapted.morseTrajectorySlice (trineShearMorsePoint z) (trineShearMorsePoint i) := by
  let e := (unaryEquiv D ![i] z).symm.subtypeEquiv
    (p := fun a ↦ nonconstantTriangleDiscs (selectedUnaryDiscs D i z a) = [])
    (q := fun a ↦ nonconstantTriangleDiscs (withAdaptivePureUnaryDiscs D (fun _ _ _ _ ↦ []) 1 ![i] z a) = [])
    (fun _ ↦ Iff.rfl)
  exact e.trans (withAdaptivePureUnary_eMorse D (fun _ _ _ _ ↦ []) i z h)

theorem selectedUnary_firstIncidence (D : Family) :
    Pearl.TriangleFirstIncidence (withMinimumCollisions D) Pearl.triangleDegreeOne
      (triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint) := by
  intro B
  let e := (unaryEquiv D ![1] 0).subtypeEquiv
    (p := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![1] 0 a = B)
    (q := fun a ↦ (withMinimumCollisions D).relClass 1 ![1] 0 a = B)
    (fun a ↦ by rw [unaryEquiv_class])
  rw [← Nat.card_congr e]
  exact withAdaptivePureUnary_firstIncidence D B

/-- The paper's first-differential comparison for this exact selector, using
the computed second-evaluation cycles at its minimum. -/
theorem selectedPaperFirstDifferential (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) :
    TrianglePearlFirstDifferential ((withMinimumCollisions D).counts hf) Pearl.triangleDegreeOne
      (V2.triangleSweepClass triangleProductStructure Incidence.axialBasePoint) :=
  Pearl.triangleFirstDifferential_of_markedIncidence _ hf _ _ _
    (triangleMarkedCycleComparison_secondEvaluationCycle _) (selectedUnary_firstIncidence D)

/-- Whenever the paper's all-arity count is formed, its unary rows are
exactly the unconditional counts of these same selected physical fibres. -/
theorem selectedPaperUnaryCoeff (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) (i z : Fin 4) :
    ((withMinimumCollisions D).counts hf).singleCoeff ![i] z = actualUnaryCount D i z := by
  rfl

theorem selectedPaperUnaryClassCoeff (D : Family) (hf : (withMinimumCollisions D).FiniteFibres)
    (i z : Fin 4) (B : IntegralTrineRelativeSecondHomology) :
    (((withMinimumCollisions D).counts hf).singleCoeff ![i] z).coeff B =
      (actualUnaryClassTable i z B : ZMod 2) := by
  rw [selectedPaperUnaryCoeff, actualUnaryCount_coeff]

theorem selectedPaperMorseParity (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) :
    Pearl.TrineMorseParity (withMinimumCollisions D) hf := by
  intro i z
  rw [selectedPaperUnaryClassCoeff]
  have hDiag : ¬ ∃ j : Fin 3, trineDiagonalBasis j = 0 := by
    rintro ⟨j, h⟩
    have he := congrArg trineRelativeMaslov h
    rw [trineRelativeMaslov_diagonalBasis, map_zero] at he
    norm_num at he
  have hSum (j k : Fin 3) : trineDiagonalBasis j + trineDiagonalBasis k ≠ 0 := by
    intro h
    have he := congrArg trineRelativeMaslov h
    rw [map_add, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis, map_zero] at he
    norm_num at he
  unfold actualUnaryClassTable
  by_cases hu : i.val + 1 = z.val
  · rw [ite_eq_left hu, ite_eq_left rfl]
    decide
  rw [ite_eq_right hu]
  by_cases hd : i.val = z.val + 1
  · rw [ite_eq_left hd, ite_eq_right hDiag]
    decide
  rw [ite_eq_right hd]
  by_cases hh : i = 3 ∧ z = 0
  · rw [ite_eq_left hh]
    have h : ¬ (trineDiagonalBasis 1 + trineDiagonalBasis 0 = 0 ∨
        trineDiagonalBasis 1 + trineDiagonalBasis 1 = 0 ∨
        trineDiagonalBasis 2 + trineDiagonalBasis 1 = 0) :=
      fun he ↦ he.elim (hSum 1 0) (fun hg ↦ hg.elim (hSum 1 1) (hSum 2 1))
    rw [ite_eq_right h]
    decide
  · rw [ite_eq_right hh]
    decide

theorem selectedPaperUnaryCompZero (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) (i z : Fin 4) :
    ∑ j : Fin 4, ((withMinimumCollisions D).counts hf).singleCoeff ![i] j *
      ((withMinimumCollisions D).counts hf).singleCoeff ![j] z = 0 := by
  simp_rw [selectedPaperUnaryCoeff]
  exact actualUnaryCount_comp_zero D i z

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
