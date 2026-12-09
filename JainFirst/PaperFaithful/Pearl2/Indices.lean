module

public import JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-!
# Geometric positivity in the individual rigid index assertion

Only the expected-dimension equality is analytic. Nonnegative Maslov index follows
from the actual tame disc maps and their exact class sum. For nullary configurations,
the existence of an actual nonconstant component proves strict positivity.
The latter is a native stability/component-realization obligation, not a numerical
Maslov-positivity hypothesis. Constant stabilizing components are permitted.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.OperationFamily

set_option backward.isDefEq.respectTransparency false

/-- CE01/CE04/AD04, adaptation. The actual component maps discharge both geometric
positivity clauses of `RigidIndex`. Only the exact Fredholm dimension equality and
the presence of a nonconstant nullary component remain as native inputs. -/
theorem rigidIndex_of_discComponents
    {I : Type} {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (D : Pearl.OperationFamily I IntegralTrineRelativeSecondHomology)
    (degree : I → ℤ) (hJ : trineProductForm.Tames J)
    (discs : ∀ n x z, D.moduli n x z →
      List (HolomorphicDisc triangleModel triangle J))
    (hclass : DiscClassAccounting D discs)
    (hdim : ∀ n x z (c : D.moduli n x z),
      degree z + (trineRelativeMaslov (D.relClass n x z c) : ℤ) =
        (∑ j, degree (x j)) + 2 - n)
    (hnullary : ∀ n x z (c : D.moduli n x z), n = 0 →
      ∃ i : Fin (discs n x z c).length, ((discs n x z c).get i).val.Nonconstant) :
    D.RigidIndex degree trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z c
  have hn : 0 ≤ (trineRelativeMaslov (D.relClass n x z c) : ℤ) := by
    rw [hclass n x z c, map_sum]
    exact Finset.sum_nonneg fun i _ ↦
      (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ _).1
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ (trineRelativeMaslov (D.relClass n x z c) : ℤ)
    exact hn
  · change degree z + (trineRelativeMaslov (D.relClass n x z c) : ℤ) = _
    exact hdim n x z c
  · intro hzero
    change 0 < (trineRelativeMaslov (D.relClass n x z c) : ℤ)
    apply lt_of_le_of_ne hn
    intro hz
    obtain ⟨i, hi⟩ := hnullary n x z c hzero
    have hμ : trineRelativeMaslov (∑ j : Fin (discs n x z c).length,
        ((discs n x z c).get j).val.relClass) = 0 := by
      rw [← hclass n x z c]
      exact hz.symm
    exact (triangleDiscFamily_maslov_zero_iff_constant
      (fun j ↦ (discs n x z c).get j) hJ).mp hμ i hi

end JainFirst.PaperFaithful.Pearl2.OperationFamily
