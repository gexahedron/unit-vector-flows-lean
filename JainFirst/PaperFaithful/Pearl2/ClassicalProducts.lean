module

public import JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.Classical
import all Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import all Mathlib.Data.Fin.Basic
import all TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import all TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import all TauCeti.Algebra.Homology.Monoidal.Cup
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Exact cup coefficients in the coherent trine bases

The previously constructed trine bases are the unit and successive powers of the
same degree-one class. This file verifies their complete degree-compatible cup
multiplication table. Every such coefficient is one; no independent degreewise
rescaling is introduced. This is the ordinary singular-cohomology calculation.

Identifying zero-disc Morse Y-tree counts with this product is a separate source
realization statement. No native Morse count or pearl count is assumed here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti
open JainFirst.PaperFaithful.Pearl

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharP k 2]

private abbrev trineSpace : TopCat := TopCat.of TrineLevel

private def generator : SingularCohomologyOver k trineSpace 1 :=
  Classical.choose (trine_singularCohomology_generated_in_positive_degrees k)

private abbrev square : SingularCohomologyOver k trineSpace 2 :=
  trineSpace.singularCup k (λ_ _).inv (λ_ _).hom 1 1 2 rfl (generator (k := k)) generator

private abbrev cube : SingularCohomologyOver k trineSpace 3 :=
  trineSpace.singularCup k (λ_ _).inv (λ_ _).hom 1 2 3 rfl (generator (k := k)) square

private theorem basis_zero :
    trineCohomologyBasis (k := k) 0 1 = trineSpace.singularCohomologyZeroOne := by
  change (singularCohomologyZeroEvalEquiv (X := trineSpace) (k := k) _).symm 1 = _
  erw [singularCohomologyZeroEvalEquiv_symm_apply]
  exact one_smul k _

private theorem basis_one : trineCohomologyBasis (k := k) 1 1 = generator := by
  change (1 : k) • generator (k := k) = generator
  exact one_smul k _

private theorem basis_two : trineCohomologyBasis (k := k) 2 1 = square := by
  change (1 : k) • square (k := k) = square
  exact one_smul k _

private theorem basis_three : trineCohomologyBasis (k := k) 3 1 = cube := by
  change (1 : k) • cube (k := k) = cube
  exact one_smul k _

omit [CharP k 2] in
private theorem coefficient_mul_comm :
    (β_ (ModuleCat.of k k) (ModuleCat.of k k)).hom ≫ (λ_ _).hom = (λ_ _).hom := by
  change (β_ (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k))).hom ≫ (λ_ _).hom = (λ_ _).hom
  rw [braiding_tensorUnit_left, Category.assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]

omit [CharP k 2] in
private theorem coefficient_comul_comm :
    (λ_ (ModuleCat.of k k)).inv ≫
      (β_ (ModuleCat.of k k) (ModuleCat.of k k)).hom = (λ_ _).inv := by
  change (λ_ (𝟙_ (ModuleCat k))).inv ≫
    (β_ (𝟙_ (ModuleCat k)) (𝟙_ (ModuleCat k))).hom = (λ_ _).inv
  rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]

private theorem square_cup_generator :
    trineSpace.singularCup k (λ_ _).inv (λ_ _).hom 2 1 3 rfl square generator = cube := by
  unfold cube
  have h := trineSpace.singularCup_gradedComm k coefficient_comul_comm
    coefficient_mul_comm rfl (generator (k := k)) (square (k := k))
  norm_num at h
  exact h

/-- AD04, adaptation. The coherent ordinary-cohomology bases have cup coefficient
one for every degree-compatible input/output triple. This is proved from the integrated
RP3 topology and unit laws, without a Morse-to-singular comparison premise. -/
theorem trineCohomologyBasis_cup (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (TopCat.of TrineLevel).singularCup k (λ_ _).inv (λ_ _).hom
      i.val j.val z.val h (trineCohomologyBasis i 1) (trineCohomologyBasis j 1) =
        trineCohomologyBasis (k := k) z 1 := by
  have hvals := h
  by_cases hi : i = 0
  · subst i
    have hz : z = j := Fin.ext (by norm_num at hvals; omega)
    subst z
    rw [basis_zero]
    exact trineSpace.singularCup_singularCohomologyZeroOne_left _ _
  by_cases hj : j = 0
  · subst j
    have hz : z = i := Fin.ext (by norm_num at hvals; omega)
    subst z
    rw [basis_zero]
    exact trineSpace.singularCup_singularCohomologyZeroOne_right _ _
  have hip : 0 < i.val := by
    have hin : i.val ≠ 0 := fun hv ↦ hi (Fin.ext hv)
    omega
  have hjp : 0 < j.val := by
    have hjn : j.val ≠ 0 := fun hv ↦ hj (Fin.ext hv)
    omega
  have hzlt := z.isLt
  by_cases hi1 : i = 1
  · subst i
    norm_num at hvals
    by_cases hj1 : j = 1
    · subst j
      have hz : z = 2 := Fin.ext (by norm_num at hvals; omega)
      subst z
      rw [basis_one, basis_two]
      unfold square
      rfl
    · have hj2 : j = 2 := Fin.ext (by
        have hjn : j.val ≠ 1 := fun hv ↦ hj1 (Fin.ext hv)
        omega)
      subst j
      have hz : z = 3 := Fin.ext (by norm_num at hvals; omega)
      subst z
      rw [basis_one, basis_two, basis_three]
      unfold cube
      rfl
  · have hi2 : i = 2 := Fin.ext (by
      have hin : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
      omega)
    subst i
    have hj1 : j = 1 := Fin.ext (by norm_num at hvals; omega)
    subst j
    have hz : z = 3 := Fin.ext (by norm_num at hvals; omega)
    subst z
    rw [basis_two, basis_one, basis_three]
    exact square_cup_generator

/-- AD04, adaptation. The preceding multiplication table is an exact coefficient
identity in the specified bases, rather than an equality only up to a nonzero scalar. -/
theorem trineCohomologyBasis_cup_coefficient (i j z : Fin 4)
    (h : i.val + j.val = z.val) :
    (trineCohomologyBasis (k := k) z).symm
      ((TopCat.of TrineLevel).singularCup k (λ_ _).inv (λ_ _).hom
        i.val j.val z.val h (trineCohomologyBasis i 1) (trineCohomologyBasis j 1)) = 1 := by
  rw [trineCohomologyBasis_cup, LinearEquiv.symm_apply_apply]

end JainFirst.PaperFaithful.Pearl2
