module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClassExcisionGrid
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCenteredRectangleChain
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorConstantRectangleChain
import all JainFirst.Floer.BoundaryScaleTransversePrism

/-!
# Read the actual small square cycle after excising a constant complementary cap

The exact original signed rectangle class difference factors through
the two-triangle cycle of the retained centered physical map, not an
assumed area or class identity.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Convexity HomologicalComplex Metric Set TauCeti Topology
open scoped BigOperators Simplicial unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {M O : Type} [TopologicalSpace M]

/-- The original finite rectangle difference reads back the centered square
cycle with the native two-label class map. -/
theorem interiorPatchDifference_excise_centered_of_constant
    (L : O → Set M) (lo hi : O) (f g : C(ℝ × ℝ,M))
    {A B C D x y r : ℝ} (hr : 0 < r)
    (hA : A ≤ x-r) (hB : x+r ≤ B) (hC : C ≤ y-r) (hD : y+r ≤ D)
    (hAgree : ∀ z : ℝ × ℝ,
      z.1 ≤ x-r ∨ x+r ≤ z.1 ∨ z.2 ≤ y-r ∨ y+r ≤ z.2 → f z = g z)
    (hf₀ : ∀ s, f (s,C) ∈ L lo) (hf₁ : ∀ s, f (s,D) ∈ L hi)
    (hg₀ : ∀ s, g (s,C) ∈ L lo) (hg₁ : ∀ s, g (s,D) ∈ L hi)
    (p : M) (hR : EqOn g (ContinuousMap.const (ℝ × ℝ) p)
      (Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r))) :
    ∃ z : (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ).cycles 2,
      (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ).iCycles 2 z =
        squareTwoChain (centeredPhysicalRead f x y r) ∧
      patchRectangleClass L lo hi f A B C D hf₀ hf₁ -
        patchRectangleClass L lo hi g A B C D hg₀ hg₁ =
          PolygonClass.absolute L
            ((SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ).homologyπ 2 z) := by
  let a := x-r
  let b := x+r
  let c := y-r
  let d := y+r
  have hab : a ≤ b := (sub_le_self x hr.le).trans (le_add_of_nonneg_right hr.le)
  have hcd : c ≤ d := (sub_le_self y hr.le).trans (le_add_of_nonneg_right hr.le)
  obtain ⟨z,hz,hcls⟩ := interiorPatchDifference_excise_labelled L lo hi f g
    hA hab hB hC hcd hD hAgree hf₀ hf₁ hg₀ hg₁
  let P := ContinuousMap.const (ℝ × ℝ) p
  have hzero := interiorPatchDifference_eq_zero_of_agree g P hab hcd hR
  have hP : patchRectangleChain P a b c d = 0 :=
    patchRectangleChain_const_eq_zero p a b c d
  have hg : patchRectangleChain g a b c d = 0 := by
    change patchRectangleChain g a b c d - patchRectangleChain P a b c d = 0 at hzero
    exact (sub_eq_zero.mp hzero).trans hP
  let F := centeredPhysicalRead f x y r
  have hz' : (SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ).iCycles 2 z =
      squareTwoChain F := calc
    _ = interiorPatchDifference f g a b c d := hz
    _ = patchRectangleChain f a b c d - patchRectangleChain g a b c d := rfl
    _ = patchRectangleChain f a b c d := by rw [hg,sub_zero]
    _ = squareTwoChain F := centeredPhysicalRead_chain f x y r
  exact ⟨z,hz',hcls⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise_centered_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise_centered_of_constant
