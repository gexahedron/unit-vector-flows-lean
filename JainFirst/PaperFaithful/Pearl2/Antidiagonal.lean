module

public import JainFirst.Floer.AntidiagonalCounts
import all JainFirst.Floer.DiscPotential

/-!
# The antidiagonal has no Maslov-two regularity problem

The integral geometric Maslov homomorphism is divisible by four. Consequently the
actual Maslov-two marked evaluation fibre is empty for every almost complex structure.
This disposes of the Maslov-two part of the homogeneous-label question for this factor;
it does not claim regularity of its Maslov-four discs or its pearl flow incidences.
-/

public noncomputable section

open TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- CE03/AD03, adaptation. There is no integral antidiagonal Maslov-two class.
This uses the actual Maslov homomorphism in the subset presentation. -/
theorem antidiagonalMaslov_ne_two (B : DiscClass antidiagonal) :
    antidiagonalMaslov B ≠ 2 := by
  intro h
  have hd := four_dvd_antidiagonalMaslov B
  rw [h] at hd
  norm_num at hd

/-- CE03/AD03, adaptation. The actual antidiagonal Maslov-two evaluation fibre is
empty at every point for every structure, before regularity or count finiteness. -/
theorem antidiagonalMaslovTwoEvaluationFiber_isEmpty
    (J : SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (p : antidiagonal) :
    IsEmpty (MaslovTwoEvaluationFiber (L := antidiagonal) J antidiagonalMaslov p) :=
  ⟨fun u ↦ antidiagonalMaslov_ne_two u.1.val u.1.property⟩

/-- CE04/AD03, construction-existence/adaptation. No analytic finiteness premise is
needed for the empty antidiagonal Maslov-two fibre; its exact integer count is zero. -/
theorem card_antidiagonalMaslovTwoEvaluationFiber
    (J : SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (p : antidiagonal) :
    Nat.card (MaslovTwoEvaluationFiber (L := antidiagonal) J antidiagonalMaslov p) = 0 := by
  let := antidiagonalMaslovTwoEvaluationFiber_isEmpty J p
  simp

end JainFirst.PaperFaithful.Pearl2
