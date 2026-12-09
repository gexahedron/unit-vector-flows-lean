module

public import JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.LocalPearlCounts
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry

/-!
# The nullary trine index window and its actual component support

The individual rigid index equation and evenness of the actual Maslov map force
every nullary solution to have output degree zero and total Maslov index two.
The actual J0 disc-component list then has one nonconstant diagonal-class disc,
with every other component constant. No count or evaluation-degree premise is used.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.OperationFamily

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (D : Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)

/-- AD04, adaptation. The exact native nullary index equation leaves only output zero
and Maslov index two. Positivity and evenness are used on individual configurations. -/
theorem nullary_index_window
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    (z : Fin 4) (c : D.moduli 0 ![] z) :
    z = 0 ∧ trineRelativeMaslov (D.relClass 0 ![] z c) = 2 := by
  obtain ⟨_, hd, hp⟩ := hindex 0 ![] z c
  let m : ℤ := trineRelativeMaslov (D.relClass 0 ![] z c)
  have hpos : 0 < m := hp rfl
  have htwo : 2 ≤ m :=
    (Int.two_le_iff_pos_of_even (trineRelativeMaslov_even _)).mpr hpos
  have heq : (z.val : ℤ) + m = 2 := by
    simp only [FloerCountData.trinePearlDegree, Fin.sum_univ_zero, Nat.cast_zero,
      zero_add, sub_zero] at hd
    change (z.val : ℤ) + m = 2 at hd
    exact hd
  have hz : z.val = 0 := by omega
  refine ⟨Fin.ext hz, ?_⟩
  change m = 2
  omega

/-- AD04, adaptation. Every nonzero nullary output fibre is empty by its individual
index theorem. No separate empty-fibre acceptance is needed. -/
theorem nullary_other_isEmpty
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    (z : Fin 4) (hz : z ≠ 0) : IsEmpty (D.moduli 0 ![] z) :=
  ⟨fun c ↦ hz (nullary_index_window D hindex z c).1⟩

/-- AD03/AD04, adaptation. Every nullary actual J0 pearl configuration lies in one
of the three diagonal classes, proved from its component maps and integral class sum.
This supplies support, rather than assuming a formula for its count. -/
theorem nullary_class_support
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    (discs : ∀ n x z, D.moduli n x z →
      List (HolomorphicDisc triangleModel triangle triangleProductStructure))
    (hclass : DiscClassAccounting D discs)
    (z : Fin 4) (c : D.moduli 0 ![] z) :
    ∃ j : Fin 3, D.relClass 0 ![] z c = trineDiagonalBasis j := by
  let us := discs 0 ![] z c
  have hμ : trineRelativeMaslov (∑ i : Fin us.length, (us.get i).val.relClass) = 2 := by
    rw [← hclass 0 ![] z c]
    exact (nullary_index_window D hindex z c).2
  obtain ⟨i, j, _, hij, hother⟩ := triangleDiscFamily_maslovTwo_unique_nonconstant
    (fun k : Fin us.length ↦ us.get k) hμ
  refine ⟨j, (hclass 0 ![] z c).trans ?_⟩
  calc
    (∑ k : Fin us.length, (us.get k).val.relClass) = (us.get i).val.relClass := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        exact Floer.V4.disc_relClass_eq_zero_of_not_nonconstant _ (hother k hki)
      · simp
    _ = trineDiagonalBasis j := hij

end JainFirst.PaperFaithful.Pearl2.OperationFamily
