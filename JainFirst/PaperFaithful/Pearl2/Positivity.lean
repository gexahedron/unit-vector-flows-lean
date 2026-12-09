module

public import JainFirst.PaperFaithful.Pearl.Classical
public import JainFirst.Floer.V4.Cards.PotentialArea
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.TrineLagrangian
import all JainFirst.TrineRelativeArea

/-!
# Positivity of actual trine pearl components

The area formula is valid for every smooth disc, and the energy gap applies to every
tame almost complex structure. Thus a finite collection of actual holomorphic discs
has total class zero exactly when every component is constant. In particular its class
is zero or has positive Maslov index. No injectivity of the Maslov homomorphism on all
relative classes is asserted.

The final adapter applies this geometric theorem to an existing `OperationFamily`.
Its only geometric input is a list of its actual disc components and the equality
identifying the recorded class with their sum. Constructing the native pearl carrier
and proving this class accounting remain separate CE01/CE04/AD04 obligations.
-/

public noncomputable section

open CategoryTheory Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- AD04, adaptation. Actual trine discs have nonnegative Maslov index, and index zero
means constancy, for every tame structure. The integral-to-class comparison is proved. -/
theorem triangleDisc_maslov_nonneg_and_zero_iff_constant
    (hJ : trineProductForm.Tames J) (u : HolomorphicDisc triangleModel triangle J) :
    0 ≤ trineRelativeMaslov u.val.relClass ∧
      (trineRelativeMaslov u.val.relClass = 0 ↔ ¬ u.val.Nonconstant) := by
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext p
    simp [triangle]
  by_cases hnc : u.val.Nonconstant
  · obtain ⟨ε, hε, hgap⟩ := exists_pos_disc_area_gap hJ isLagrangianEmbedding_trineLevel
    rw [hrange] at hgap
    have hpos : 0 < u.val.area trineProductForm :=
      hε.trans_le (u.le_area_of_gap hgap hnc)
    rw [Floer.V4.triangleDisc_area_eq_pi_mul_maslov] at hpos
    have hμR : 0 < (trineRelativeMaslov u.val.relClass : ℝ) :=
      pos_of_mul_pos_right hpos Real.pi_pos.le
    have hμ : 0 < (trineRelativeMaslov u.val.relClass : ℤ) := by exact_mod_cast hμR
    exact ⟨hμ.le, iff_of_false (ne_of_gt hμ) (not_not.mpr hnc)⟩
  · have hc := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant u.val hnc
    have hμ : trineRelativeMaslov u.val.relClass = 0 := by rw [hc, map_zero]
    exact ⟨hμ.ge, iff_of_true hμ hnc⟩

/-- AD04, adaptation. A nonconstant actual tame trine disc costs at least two Maslov
units. Evenness is a proved property of the geometric relative Maslov class. -/
theorem triangleDisc_two_le_maslov (hJ : trineProductForm.Tames J)
    (u : HolomorphicDisc triangleModel triangle J) (hu : u.val.Nonconstant) :
    2 ≤ trineRelativeMaslov u.val.relClass := by
  obtain ⟨hn, hz⟩ := triangleDisc_maslov_nonneg_and_zero_iff_constant hJ u
  have hne : trineRelativeMaslov u.val.relClass ≠ 0 := fun h ↦ hz.mp h hu
  exact (Int.two_le_iff_pos_of_even (trineRelativeMaslov_even u.val.relClass)).2
    (lt_of_le_of_ne hn (Ne.symm hne))

/-- AD04, adaptation. On actual holomorphic trine discs, unlike arbitrary relative
classes, Maslov zero and relative-class zero are equivalent. -/
theorem triangleDisc_class_zero_iff_maslov_zero (hJ : trineProductForm.Tames J)
    (u : HolomorphicDisc triangleModel triangle J) :
    u.val.relClass = 0 ↔ trineRelativeMaslov u.val.relClass = 0 := by
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact Floer.V4.disc_relClass_eq_zero_of_not_nonconstant u.val
      ((triangleDisc_maslov_nonneg_and_zero_iff_constant hJ u).2.mp h)

/-- AD04, adaptation. The trine Maslov kernel contains nonzero integral classes.
This concrete example explains why positivity must concern actual configurations. -/
theorem trineDiagonalDifference_ne_zero :
    trineDiagonalBasis 0 - trineDiagonalBasis 1 ≠ 0 := by
  intro h
  have he := congrArg (fun B ↦ trineIntersection B 0) h
  simp only [map_sub, trineIntersection_trineDiagonalBasis, map_zero,
    Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same, Pi.single_eq_of_ne
      (show (0 : Fin 3) ≠ 1 by decide), sub_zero] at he
  exact one_ne_zero he

/-- AD04, adaptation. The displayed nonzero diagonal difference has Maslov index zero. -/
theorem trineDiagonalDifference_maslov_zero :
    trineRelativeMaslov (trineDiagonalBasis 0 - trineDiagonalBasis 1) = 0 := by
  rw [map_sub, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis, sub_self]

/-- AD04, adaptation. No actual tame holomorphic trine disc represents that nonzero
Maslov-zero class. This is a geometric exclusion, rather than an algebraic assertion
that the Maslov homomorphism has trivial kernel. -/
theorem triangleDisc_class_ne_diagonalDifference (hJ : trineProductForm.Tames J)
    (u : HolomorphicDisc triangleModel triangle J) :
    u.val.relClass ≠ trineDiagonalBasis 0 - trineDiagonalBasis 1 := by
  intro h
  have hμ : trineRelativeMaslov u.val.relClass = 0 := by
    rw [h, trineDiagonalDifference_maslov_zero]
  have hz := (triangleDisc_class_zero_iff_maslov_zero hJ u).mpr hμ
  exact trineDiagonalDifference_ne_zero (h.symm.trans hz)

variable {ι : Type*} [Fintype ι]
  (u : ι → HolomorphicDisc triangleModel triangle J)

/-- AD04, adaptation. Total area of the actual disc components is `π` times the
Maslov index of their total integral class, with no constant-disc correction. -/
theorem triangleDiscFamily_area_eq_pi_mul_maslov :
    (∑ i, (u i).val.area trineProductForm) =
      Real.pi * (trineRelativeMaslov (∑ i, (u i).val.relClass) : ℝ) := by
  simp_rw [Floer.V4.triangleDisc_area_eq_pi_mul_maslov]
  rw [map_sum, Int.cast_sum, Finset.mul_sum]

/-- AD04, adaptation. Total Maslov zero forces every actual component disc to be
constant. This includes empty collections and constant stabilizing components. -/
theorem triangleDiscFamily_maslov_zero_iff_constant (hJ : trineProductForm.Tames J) :
    trineRelativeMaslov (∑ i, (u i).val.relClass) = 0 ↔
      ∀ i, ¬ (u i).val.Nonconstant := by
  rw [map_sum]
  constructor
  · intro h i
    apply (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ (u i)).2.mp
    apply le_antisymm _ (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ (u i)).1
    calc
      _ ≤ ∑ j, trineRelativeMaslov (u j).val.relClass :=
        Finset.single_le_sum (fun j _ ↦
          (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ (u j)).1)
          (Finset.mem_univ i)
      _ = 0 := h
  · intro h
    exact Finset.sum_eq_zero fun i _ ↦
      (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ (u i)).2.mpr (h i)

/-- AD04, adaptation. A finite collection of actual holomorphic discs has class zero
exactly when all its discs are constant. No statement about the whole Maslov kernel is used. -/
theorem triangleDiscFamily_class_zero_iff_constant (hJ : trineProductForm.Tames J) :
    (∑ i, (u i).val.relClass) = 0 ↔ ∀ i, ¬ (u i).val.Nonconstant := by
  constructor
  · intro h
    apply (triangleDiscFamily_maslov_zero_iff_constant u hJ).mp
    rw [h, map_zero]
  · intro h
    exact Finset.sum_eq_zero fun i _ ↦
      Floer.V4.disc_relClass_eq_zero_of_not_nonconstant (u i).val (h i)

/-- AD04, adaptation. A finite actual holomorphic component family has class zero or
positive Maslov index. This is the geometric content of `PositiveClasses`. -/
theorem triangleDiscFamily_class_zero_or_maslov_pos (hJ : trineProductForm.Tames J) :
    (∑ i, (u i).val.relClass) = 0 ∨
      0 < trineRelativeMaslov (∑ i, (u i).val.relClass) := by
  have hn : 0 ≤ trineRelativeMaslov (∑ i, (u i).val.relClass) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ ↦
      (triangleDisc_maslov_nonneg_and_zero_iff_constant hJ (u i)).1
  by_cases hz : trineRelativeMaslov (∑ i, (u i).val.relClass) = 0
  · exact Or.inl ((triangleDiscFamily_class_zero_iff_constant u hJ).mpr
      ((triangleDiscFamily_maslov_zero_iff_constant u hJ).mp hz))
  · exact Or.inr (lt_of_le_of_ne hn (Ne.symm hz))

/-- AD03/AD04, adaptation. A Maslov-two `J₀` pearl has precisely one nonconstant disc;
that disc has one of the three diagonal classes and all other discs are constant. -/
theorem triangleDiscFamily_maslovTwo_unique_nonconstant
    (v : ι → HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov (∑ i, (v i).val.relClass) = 2) :
    ∃ i j, (v i).val.Nonconstant ∧ (v i).val.relClass = trineDiagonalBasis j ∧
      ∀ k, k ≠ i → ¬ (v k).val.Nonconstant := by
  obtain ⟨i, j, hij, hzero⟩ := Floer.V4.triangleProduct_maslovTwo_family_support v
    (by simpa only [map_sum] using hμ)
  refine ⟨i, j, ?_, hij, fun k hk ↦ ?_⟩
  · by_contra hn
    have hc := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant (v i).val hn
    have hm := congrArg (fun B ↦ (trineRelativeMaslov B : ℤ)) (hij.symm.trans hc)
    rw [map_zero, trineRelativeMaslov_diagonalBasis] at hm
    norm_num at hm
  · apply (triangleDisc_maslov_nonneg_and_zero_iff_constant
      triangleProductStructure_tames (v k)).2.mp
    rw [hzero k hk, map_zero]

namespace OperationFamily

variable {I : Type} (D : Pearl.OperationFamily I IntegralTrineRelativeSecondHomology)

/-- CE01/CE04/AD04, adaptation. The actual disc list and its full integral class-sum
identity discharge positivity for a supplied native pearl family. No energy, regularity,
compactness, count parity, or `PositiveClasses` premise remains in this adapter. -/
theorem positiveClasses_of_discComponents (hJ : trineProductForm.Tames J)
    (discs : ∀ n x z, D.moduli n x z →
      List (HolomorphicDisc triangleModel triangle J))
    (hclass : ∀ n x z (c : D.moduli n x z),
      D.relClass n x z c = ∑ i : Fin (discs n x z c).length,
        ((discs n x z c).get i).val.relClass) :
    D.PositiveClasses trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z c
  rw [hclass n x z c]
  exact triangleDiscFamily_class_zero_or_maslov_pos
    (fun i ↦ (discs n x z c).get i) hJ

end OperationFamily

end JainFirst.PaperFaithful.Pearl2
