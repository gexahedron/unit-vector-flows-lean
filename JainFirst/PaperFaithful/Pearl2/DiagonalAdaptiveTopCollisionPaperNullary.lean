module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionSelection
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-! The changed actual top-compatible nullary data satisfy the paper's evaluation interface. -/

public noncomputable section

open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection Pearl

set_option backward.isDefEq.respectTransparency false

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

def selectedTopNullaryEquiv (D : Family) :
    (withTopCollisionNullary D).moduli 0 ![] 0 ≃ TopCollisionNullaryFibre where
  toFun
    | .inl a => a.val
    | .inr (.inl a) => ((by decide : (0 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  invFun a := .inl ⟨a, rfl, rfl⟩
  left_inv
    | .inl _ => rfl
    | .inr (.inl a) => ((by decide : (0 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  right_inv _ := rfl

/-- This forgets only the forced physical nullary ray and retains the
actual marked disc orbit in each class. -/
def selectedTopNullaryEquivDisc (D : Family) :
    (withTopCollisionNullary D).moduli 0 ![] 0 ≃ TriangleEvaluationFibre p₃ :=
  ((selectedTopNullaryEquiv D).trans topCollisionNullaryPartition).trans
    (Equiv.sigmaCongrRight (fun B ↦ topCollisionNullaryClassEquivDisc B.val))

theorem selectedTopNullaryEquivDisc_class (D : Family)
    (a : (withTopCollisionNullary D).moduli 0 ![] 0) :
    (withTopCollisionNullary D).relClass 0 ![] 0 a =
      triangleEvaluationClass p₃ (selectedTopNullaryEquivDisc D a) := by
  obtain ⟨u, rfl⟩ := (selectedTopNullaryEquiv D).symm.surjective a
  unfold selectedTopNullaryEquivDisc
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  change trineDiagonalBasis u.1 = (topCollisionNullaryPartition u).1.val
  exact (topCollisionNullaryPartition_class u).symm

theorem selectedTopNullary_realization (D : Family) :
    Pearl.TriangleNullaryRealization (withTopCollisionNullary D) p₃ := by
  refine ⟨?_, selectedTopNullaryEquivDisc D, selectedTopNullaryEquivDisc_class D⟩
  intro z hz
  exact ⟨(selectedNullaryOffMinimum_isEmpty D z hz).false ∘ withTopCollisionNullaryEquiv D 0 ![] z⟩

theorem selectedTopPaperCurvature (D : Family) (hf : (withTopCollisionNullary D).FiniteFibres) :
    TrianglePearlCurvature ((withTopCollisionNullary D).counts hf)
      (triangleEvaluationCount triangleProductStructure p₃) :=
  Pearl.triangleCurvature_of_nullaryRealization _ hf _ (selectedTopNullary_realization D)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
