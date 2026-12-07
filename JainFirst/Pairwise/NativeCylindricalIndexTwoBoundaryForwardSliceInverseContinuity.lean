module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardAugmentedOperator
public import JainFirst.Unconditional.Gluing.StrongParametricNewton

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! A true local family of right inverses on the original moving
physical phase kernel; invert the augmented operator against ONE
reference inverse after the actual source trivialization. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4300000

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- Around a reference length, the exact phase-sliced right inverse
has a continuous local choice, and that choice at the reference is
the very same previously obtained inverse (not merely any right
inverse). The moving source has been transported by its actual gauge;
the varying two rows `Λ` are the physical ones, and the range identity
is exact. -/
theorem exists_cylindrical_continuous_phaseRightInverse {α : Type} [TopologicalSpace α]
    (D : α → X →L[ℝ] Y) (Λ : α → X →L[ℝ] Z) (a₀ : α)
    (hAug : Continuous (fun p ↦ (D p).prod (Λ p)))
    (Q₀ : Y →L[ℝ] X) (hD₀ : (D a₀).comp Q₀ = ContinuousLinearMap.id ℝ Y)
    (hR₀ : Q₀.range = (Λ a₀).ker) (hP₀ : Surjective (Λ a₀)) :
    ∃ (U : Set α) (_hU : IsOpen U) (ha : a₀ ∈ U) (B : ℝ) (Q : U → Y →L[ℝ] X),
      0 ≤ B ∧ Q ⟨a₀,ha⟩ = Q₀ ∧
      (∀ y : Y, Continuous (fun p ↦ Q p y)) ∧
      ∀ p : U, (D p.val).comp (Q p) = ContinuousLinearMap.id ℝ Y ∧
        (Q p).range = (Λ p.val).ker ∧ ‖Q p‖ ≤ B := by
  let A (p : α) := (D p).prod (Λ p)
  obtain ⟨e,he⟩ := cylindrical_augmented_isInvertible_of_phaseRightInverse (D a₀) (Λ a₀) Q₀ hD₀ hR₀ hP₀
  let S : (Y × Z) →L[ℝ] X := e.symm.toContinuousLinearMap
  have hA0 : A a₀ = e.toContinuousLinearMap := he.symm
  have hId : (A a₀).comp S = ContinuousLinearMap.id ℝ (Y × Z) := by
    rw [hA0]
    apply ContinuousLinearMap.ext
    intro w
    exact e.apply_symm_apply w
  let U : Set α := {p | ‖(A p).comp S - ContinuousLinearMap.id ℝ (Y × Z)‖ < 1/2} ∩
    {p | ‖A p‖ < ‖A a₀‖+1}
  have hU : IsOpen U :=
    (isOpen_lt ((hAug.clm_comp continuous_const).sub continuous_const).norm continuous_const).inter
      (isOpen_lt hAug.norm continuous_const)
  have ha : a₀ ∈ U := by
    refine ⟨?_,?_⟩
    · change ‖(A a₀).comp S - ContinuousLinearMap.id ℝ (Y × Z)‖ < 1/2
      rw [hId,sub_self,norm_zero]
      norm_num
    · change ‖A a₀‖ < ‖A a₀‖+1
      linarith
  let N (p : U) : (Y × Z) →L[ℝ] X := neumannRightInverse (A p.val) S
  let incl : Y →L[ℝ] (Y × Z) := (ContinuousLinearMap.id ℝ Y).prod 0
  let Q (p : U) := (N p).comp incl
  have hNnorm (p : U) : ‖N p‖ ≤ 2*‖S‖ := by
    have hh := norm_neumannRightInverse_le (A p.val) S (b := ‖S‖) (θ := 1/2)
      le_rfl (by norm_num) p.property.1.le
    change ‖N p‖ ≤ 2*‖S‖
    norm_num at hh
    linarith
  have hCont (y : Y × Z) : Continuous (fun p : U ↦ N p y) :=
    continuous_neumannRightInverse_apply
      (D := fun p : U ↦ A p.val) (S := fun _ : U ↦ S)
      (a := ‖A a₀‖+1) (b := ‖S‖) (θ := 1/2)
      (fun p ↦ p.property.2.le) (fun _ ↦ le_rfl) (by norm_num)
      (fun p ↦ p.property.1.le)
      (fun x ↦ ((hAug.comp continuous_subtype_val).clm_apply continuous_const : Continuous fun p : U ↦ A p.val x))
      (fun _ ↦ continuous_const) y
  have hRight (p : U) (y : Y × Z) : A p.val (N p y) = y := by
    exact DFunLike.congr_fun (neumannRightInverse_spec (A p.val) S (p.property.1.trans
      (by norm_num : (1/2 : ℝ) < 1))).1 y
  have hLeft (p : U) (x : X) : N p (A p.val x) = x := by
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    have h := DFunLike.congr_fun
      (ring_inverse_comp_spec (A p.val) S (p.property.1.trans (by norm_num : (1/2 : ℝ) < 1))).1 y
    change S (Ring.inverse ((A p.val).comp S) (A p.val (S y))) = S y
    exact congrArg S h
  have hBoth (p : U) (y : Y) : A p.val (Q p y) = (y,0) := hRight p (y,0)
  have hQnorm (p : U) : ‖Q p‖ ≤ 2*‖S‖ := by
    have hi : ‖incl‖ ≤ 1 := by
      change ‖(ContinuousLinearMap.id ℝ Y).prod (0 : Y →L[ℝ] Z)‖ ≤ 1
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact ContinuousLinearMap.norm_id_le
    exact ((N p).opNorm_comp_le incl).trans (by
      calc
        ‖N p‖*‖incl‖ ≤ ‖N p‖*1 := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using hNnorm p)
  refine ⟨U,hU,ha,2*‖S‖,Q,by positivity,?_,fun y ↦ hCont (incl y),?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply e.injective
    have h₀ : A a₀ (Q₀ y) = (y,0) := by
      have hR : Q₀ y ∈ (Λ a₀).ker := hR₀ ▸ (show Q₀ y ∈ Q₀.range from ⟨y,rfl⟩)
      change (D a₀ (Q₀ y),Λ a₀ (Q₀ y)) = _
      exact Prod.ext (DFunLike.congr_fun hD₀ y) hR
    have h := (hBoth ⟨a₀,ha⟩ y).trans h₀.symm
    rw [hA0] at h
    exact h
  · intro p
    refine ⟨?_,?_,hQnorm p⟩
    · apply ContinuousLinearMap.ext
      intro y
      exact congrArg Prod.fst (hBoth p y)
    · ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact congrArg Prod.snd (hBoth p y)
      · intro hx
        refine ⟨D p.val x,?_⟩
        have hPair : A p.val x = (D p.val x,0) := Prod.ext rfl hx
        change N p (D p.val x,0) = x
        rw [← hPair]
        exact hLeft p x

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_continuous_phaseRightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_continuous_phaseRightInverse
