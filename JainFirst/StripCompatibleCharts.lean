module

public import JainFirst.StripCayleyAtlas
import all JainFirst.StripCayleyAtlas

/-!
# Compatible Cayley charts and prescribed boundary values

The algebraic compatible Cayley equivalence is a homeomorphism for the actual operator
norm topology. The inverse and all changes of compatible base are restrictions of the
smooth rational maps of `StripCayleyAtlas`. Coordinate changes commute with changes of
linear frame. Vanishing of the coordinate is exactly equality with the base structure,
so the same construction fixes any prescribed boundary set, without a collar assumption.
This is a fibre chart; a topology and smooth atlas on bundle sections remain separate.
-/

public noncomputable section

open Function Set TauCeti
open scoped Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm V} {J₀ : AlmostComplexStructure V}

/-- The continuous endomorphism Cayley coordinate, with its actual operator norm. -/
def compatibleCayleyCoordinate (J₀ J : AlmostComplexStructure V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (J₀.cayley J)

/-- The forward compatible coordinate is precisely the ambient rational chart. -/
theorem compatibleCayleyCoordinate_eq (J : AlmostComplexStructure V) :
    compatibleCayleyCoordinate J₀ J =
      cayleyFormula (LinearMap.toContinuousLinearMap J₀.toLinearMap)
        (LinearMap.toContinuousLinearMap J.toLinearMap) :=
  J₀.toContinuousLinearMap_cayley J rfl rfl

/-- Vanishing of a compatible coordinate is exactly equality with its base. -/
theorem compatibleCayleyCoordinate_eq_zero_iff (h₀ : σ.Compatible J₀)
    {J : AlmostComplexStructure V} (hJ : σ.Tames J) :
    compatibleCayleyCoordinate J₀ J = 0 ↔ J = J₀ := by
  constructor
  · intro h
    apply h₀.eq_of_cayley_eq hJ h₀.tames
    rw [AlmostComplexStructure.cayley_self]
    exact LinearMap.toContinuousLinearMap.injective (by simpa [compatibleCayleyCoordinate] using h)
  · rintro rfl
    simp [compatibleCayleyCoordinate]

/-- The compatible Cayley ball in continuous endomorphisms. Its topology is inherited
from the operator norm, without choosing a new topology on algebraic endomorphisms. -/
abbrev compatibleCayleyCoordinates (σ : SymplecticForm V) (J₀ : AlmostComplexStructure V) :=
  {C : V →L[ℝ] V // C.toLinearMap ∈ σ.compatibleCayleyBall J₀}

/-- The compatible fibre is homeomorphic to its Cayley ball in the operator norm. -/
def compatibleCayleyHomeomorph (h₀ : σ.Compatible J₀) :
    {J : AlmostComplexStructure V // σ.Compatible J} ≃ₜ
      compatibleCayleyCoordinates σ J₀ where
  toFun J := ⟨compatibleCayleyCoordinate J₀ J, by
    simpa only [compatibleCayleyCoordinate, LinearMap.coe_toContinuousLinearMap] using
      (h₀.cayley_mem_compatibleCayleyBall_iff J.property.tames).2 J.property⟩
  invFun C := h₀.compatibleCayleyEquiv.symm ⟨C.val.toLinearMap, C.property⟩
  left_inv J := by
    simp only [compatibleCayleyCoordinate, LinearMap.coe_toContinuousLinearMap]
    apply Eq.trans _ (h₀.compatibleCayleyEquiv.symm_apply_apply J)
    apply congrArg h₀.compatibleCayleyEquiv.symm
    exact Subtype.ext (h₀.compatibleCayleyEquiv_apply_coe J).symm
  right_inv C := by
    apply Subtype.ext
    ext v
    simpa only [compatibleCayleyCoordinate, LinearMap.coe_toContinuousLinearMap,
      LinearMap.coe_toContinuousLinearMap',
      ContinuousLinearMap.coe_coe,
      SymplecticForm.Compatible.compatibleCayleyEquiv_apply_coe] using
      congrArg (fun D : σ.compatibleCayleyBall J₀ ↦ D.val v)
        (h₀.compatibleCayleyEquiv.apply_symm_apply
        ⟨C.val.toLinearMap, C.property⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.2
    intro J
    simp only [compatibleCayleyCoordinate_eq]
    have hc : Continuous (fun K : {K : AlmostComplexStructure V // σ.Compatible K} ↦
        LinearMap.toContinuousLinearMap K.val.toLinearMap) :=
      AlmostComplexStructure.isEmbedding_toContinuousLinearMap.continuous.comp
        continuous_subtype_val
    exact (contDiffAt_cayleyFormula (n := 0)
      (h₀.tames.isUnit_one_sub_mul_of_toLinearMap J.property.tames
        (LinearMap.coe_toContinuousLinearMap J₀.toLinearMap)
        (LinearMap.coe_toContinuousLinearMap J.val.toLinearMap))).continuousAt.comp
        (f := fun K : {K : AlmostComplexStructure V // σ.Compatible K} ↦
          (LinearMap.toContinuousLinearMap J₀.toLinearMap,
            LinearMap.toContinuousLinearMap K.val.toLinearMap))
        (continuousAt_const.prodMk hc.continuousAt)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply AlmostComplexStructure.continuous_iff.2
    change Continuous (fun C : compatibleCayleyCoordinates σ J₀ ↦
      LinearMap.toContinuousLinearMap
        (h₀.compatibleCayleyEquiv.symm ⟨C.val.toLinearMap, C.property⟩).val.toLinearMap)
    simp_rw [SymplecticForm.Compatible.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap]
    apply continuous_iff_continuousAt.2
    intro C
    have hC := SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall C.property)
    exact ((contDiffAt_inverseCayleyFormula (n := 0) hC).continuousAt.comp
      (f := fun D : compatibleCayleyCoordinates σ J₀ ↦
        (LinearMap.toContinuousLinearMap J₀.toLinearMap, D.val))
      (continuousAt_const.prodMk continuousAt_subtype_val))

/-- Inverse compatible coordinates are given by the smooth ambient inverse expression. -/
theorem compatibleCayleyHomeomorph_symm_formula (h₀ : σ.Compatible J₀)
    (C : compatibleCayleyCoordinates σ J₀) :
    LinearMap.toContinuousLinearMap ((compatibleCayleyHomeomorph h₀).symm C).val.toLinearMap =
      inverseCayleyFormula (LinearMap.toContinuousLinearMap J₀.toLinearMap) C.val :=
  h₀.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap C.val C.property

/-- Transition between two compatible fibres is the ambient smooth rational change of base. -/
theorem compatibleCayleyHomeomorph_transition (h₀ : σ.Compatible J₀)
    {J₁ : AlmostComplexStructure V} (h₁ : σ.Compatible J₁)
    (C : compatibleCayleyCoordinates σ J₀) :
    ((compatibleCayleyHomeomorph h₁) ((compatibleCayleyHomeomorph h₀).symm C)).val =
      cayleyTransition (LinearMap.toContinuousLinearMap J₀.toLinearMap)
        (LinearMap.toContinuousLinearMap J₁.toLinearMap) C.val := by
  change compatibleCayleyCoordinate J₁ _ = _
  rw [compatibleCayleyCoordinate_eq, compatibleCayleyHomeomorph_symm_formula]
  rfl

/-- Prescribing the base structure on any set, including just the boundary, is equivalent
to vanishing of its Cayley coordinate there. -/
theorem eqOn_base_iff_cayleyCoordinate_zero {X : Type*} {J : X → AlmostComplexStructure V}
    (h₀ : σ.Compatible J₀) (hJ : ∀ x, σ.Tames (J x)) (S : Set X) :
    EqOn J (fun _ ↦ J₀) S ↔
      EqOn (fun x ↦ compatibleCayleyCoordinate J₀ (J x)) 0 S := by
  exact forall₂_congr fun x _ ↦ (compatibleCayleyCoordinate_eq_zero_iff h₀ (hJ x)).symm

omit [FiniteDimensional ℝ V] in
/-- Conjugation of a frame commutes with every compatible coordinate change. -/
theorem conj_cayleyTransition {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) (A B C : V →L[ℝ] V) :
    e.conjContinuousAlgEquiv (cayleyTransition A B C) =
      cayleyTransition (e.conjContinuousAlgEquiv A) (e.conjContinuousAlgEquiv B)
        (e.conjContinuousAlgEquiv C) :=
  map_cayleyTransition e.conjContinuousAlgEquiv.toRingEquiv A B C

end JainFirst.UREG
