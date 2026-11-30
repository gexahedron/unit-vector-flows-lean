module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
public import JainFirst.PaperFaithful.Pearl2.MiddleUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily

/-! The actual unary branch inserted into the existing operation family type. -/

public noncomputable section

open TauCeti
open JainFirst.Floer
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

/-- The positive unary branch uses the explicit trine field and physical
unbroken string carrier. Arity zero and higher arities use the supplied data. -/
@[expose] def withAdaptiveUnary (D : Family) : Family where
  moduli
    | 0, x, z => D.moduli 0 x z
    | 1, x, z => RigidFibre (x 0) z
    | n + 2, x, z => D.moduli (n + 2) x z
  relClass
    | 0, x, z, a => D.relClass 0 x z a
    | 1, _, _, a => a.2.val.relClass
    | n + 2, x, z, a => D.relClass (n + 2) x z a

def withAdaptiveUnaryDiscs (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc) :
    ∀ n x z, (withAdaptiveUnary D).moduli n x z → List TrineDisc
  | 0, x, z, a => d 0 x z a
  | 1, _, _, a => a.2.val.discs
  | n + 2, x, z, a => d (n + 2) x z a

theorem unary_classAccounting (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc)
    (x : Fin 1 → Fin 4) (z : Fin 4) (a : (withAdaptiveUnary D).moduli 1 x z) :
    (withAdaptiveUnary D).relClass 1 x z a =
      ∑ j : Fin (withAdaptiveUnaryDiscs D d 1 x z a).length,
        ((withAdaptiveUnaryDiscs D d 1 x z a).get j).val.relClass :=
  a.2.val.relClass_eq_discs

theorem unary_rigidIndex (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4)
    (a : (withAdaptiveUnary D).moduli 1 x z) :
    2 ≤ trineRelativeMaslov ((withAdaptiveUnary D).relClass 1 x z a) ∧
      (z.val : ℤ) + trineRelativeMaslov ((withAdaptiveUnary D).relClass 1 x z a) =
        (x 0).val + 1 := by
  have h := a.2.val.two_mul_length_le_maslov
  have hd := a.2.property
  rw [String.expectedDimension_eq] at hd
  change 2 ≤ trineRelativeMaslov a.2.val.relClass ∧
    (z.val : ℤ) + trineRelativeMaslov a.2.val.relClass = (x 0).val + 1
  refine ⟨?_, by linarith only [hd]⟩
  have hn : 0 ≤ (a.1 : ℤ) := Int.natCast_nonneg _
  push_cast at h
  linarith only [h, hn]

def firstEntryEquiv (D : Family) : (withAdaptiveUnary D).moduli 1 ![1] 0 ≃
    Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  (rigidAdjacentEquiv 1 0 (by decide)).trans (RoundUnary.rigidFirstEquiv.trans FirstUnaryStrings.equivIncidence)

theorem firstEntryEquiv_class (D : Family) (a : (withAdaptiveUnary D).moduli 1 ![1] 0) :
    (withAdaptiveUnary D).relClass 1 ![1] 0 a = trineDiagonalBasis (firstEntryEquiv D a).1 := by
  have h := rigidAdjacentEquiv_class 1 0 (by decide) a
  exact h.symm.trans (FirstUnaryStrings.equivIncidence_relClass
    (RoundUnary.rigidFirstEquiv (rigidAdjacentEquiv 1 0 (by decide) a)))

/-- The existing first-incidence requirement holds on the literal selected
operation family for the new, fully specified trine field. -/
theorem triangleFirstIncidence (D : Family) : Pearl.TriangleFirstIncidence (withAdaptiveUnary D)
    Pearl.triangleDegreeOne (triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint) := by
  refine triangleFirstIncidence_of_evaluationEquivalence (withAdaptiveUnary D) Incidence.axialBasePoint
    Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero _ (fun _ ↦ rfl)
    ((firstEntryEquiv D).trans Incidence.twoMarkedIncidenceEquivEvaluationFibre) ?_
  intro a
  exact (firstEntryEquiv_class D a).trans
    (Incidence.twoMarkedIncidenceEquivEvaluationFibre_class (firstEntryEquiv D a)).symm

def middleEntryEquiv (D : Family) : Fin 3 × Bool ≃ (withAdaptiveUnary D).moduli 1 ![2] 1 :=
  MiddleUnary.rigidMiddleEquiv.trans (rigidAdjacentEquiv 2 1 (by decide)).symm

theorem middleEntryEquiv_class (D : Family) (a : Fin 3 × Bool) :
    (withAdaptiveUnary D).relClass 1 ![2] 1 (middleEntryEquiv D a) = trineDiagonalBasis a.1 := by
  have h := rigidAdjacentEquiv_class 2 1 (by decide) (middleEntryEquiv D a)
  rw [show rigidAdjacentEquiv 2 1 (by decide) (middleEntryEquiv D a) = MiddleUnary.rigidMiddleEquiv a from
    (rigidAdjacentEquiv 2 1 (by decide)).apply_symm_apply _] at h
  exact h.symm.trans (MiddleUnary.rigidMiddleEquiv_class a)

def topEntryEquiv (D : Family) : Fin 3 ≃ (withAdaptiveUnary D).moduli 1 ![3] 2 :=
  TopUnary.rigidTopEquiv.trans (rigidAdjacentEquiv 3 2 (by decide)).symm

theorem topEntryEquiv_class (D : Family) (a : Fin 3) :
    (withAdaptiveUnary D).relClass 1 ![3] 2 (topEntryEquiv D a) = trineDiagonalBasis a := by
  have h := rigidAdjacentEquiv_class 3 2 (by decide) (topEntryEquiv D a)
  rw [show rigidAdjacentEquiv 3 2 (by decide) (topEntryEquiv D a) = TopUnary.rigidTopEquiv a from
    (rigidAdjacentEquiv 3 2 (by decide)).apply_symm_apply _] at h
  exact h.symm.trans (TopUnary.rigidTopEquiv_class a)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
