module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClassExcision
public import Mathlib.Analysis.Convex.Combination
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.RelativeEvaluationCore

/-!
# Excision of one actual supported interior rectangle

Four cuts reduce the difference of the original strip's labelled class
to the absolute chain in its compact replacement rectangle. This is an
identity in the original labelled group, not in the group obtained by
adding an artificial middle label. The inside singular cycle has its
unmodified complex orientation on the true physical coordinates.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Simplicial

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
attribute [local instance] moduleConvexSpace

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" M => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ

variable {M O : Type} [TopologicalSpace M]

private theorem affineMap_mem_patch {n : ℕ} (v : Fin (n+1) → ℝ × ℝ)
    (w : StdSimplex ℝ (Fin (n+1))) {a b c d : ℝ}
    (hv : ∀ i, v i ∈ Icc a b ×ˢ Icc c d) :
    StdSimplex.affineMapMk v w ∈ Icc a b ×ˢ Icc c d := by
  rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype]
  have hTot : (∑ i, w.weights i) = 1 := by
    have h := w.total
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    exact h
  exact ((convex_Icc a b).prod (convex_Icc c d)).sum_mem
    (fun i _ ↦ w.weights_nonneg i) hTot (fun i _ ↦ hv i)

/-- Maps agreeing on an entire cut rectangle have zero difference of
the actual two affine triangles, before any homology quotient. -/
theorem interiorPatchDifference_eq_zero_of_agree
    (f g : C(ℝ × ℝ,M)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : EqOn f g (Icc a b ×ˢ Icc c d)) :
    interiorPatchDifference f g a b c d = 0 := by
  have he (v : Fin 3 → ℝ × ℝ) (hv : ∀ i, v i ∈ Icc a b ×ˢ Icc c d) :
      affineChain f v = affineChain g v := by
    unfold affineChain
    congr 1
    exact ContinuousMap.ext fun w ↦ h (affineMap_mem_patch v w hv)
  have h₁ : affineChain f ![(a,c),(b,c),(b,d)] = affineChain g ![(a,c),(b,c),(b,d)] :=
    he _ (by
      intro i; fin_cases i
      · exact ⟨left_mem_Icc.2 hab,left_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab,left_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab,right_mem_Icc.2 hcd⟩)
  have h₂ : affineChain f ![(a,c),(a,d),(b,d)] = affineChain g ![(a,c),(a,d),(b,d)] :=
    he _ (by
      intro i; fin_cases i
      · exact ⟨left_mem_Icc.2 hab,left_mem_Icc.2 hcd⟩
      · exact ⟨left_mem_Icc.2 hab,right_mem_Icc.2 hcd⟩
      · exact ⟨right_mem_Icc.2 hab,right_mem_Icc.2 hcd⟩)
  rw [interiorPatchDifference,patchRectangleChain,patchRectangleChain,h₁,h₂,sub_self]

/-- The geometric full rectangle agrees with the small supported patch
up to an explicit sum of four three-dimensional affine prisms. -/
theorem interiorPatchDifference_excise
    (f g : C(ℝ × ℝ,M)) {A a b B C c d D : ℝ}
    (hA : A ≤ a) (hab : a ≤ b) (hB : b ≤ B)
    (hC : C ≤ c) (hcd : c ≤ d) (hD : d ≤ D)
    (h : ∀ z : ℝ × ℝ, z.1 ≤ a ∨ b ≤ z.1 ∨ z.2 ≤ c ∨ d ≤ z.2 → f z = g z) :
    ∃ P : (Cₛ M).X 3, (Cₛ M).d 3 2 P =
      interiorPatchDifference f g A B C D - interiorPatchDifference f g a b c d := by
  obtain ⟨P₁,h₁⟩ := interiorPatchDifference_longitudinal_cut f g A a B C D
    (fun s ↦ h (s,C) (Or.inr (Or.inr (Or.inl hC))))
    (fun s ↦ h (s,D) (Or.inr (Or.inr (Or.inr hD))))
  obtain ⟨P₂,h₂⟩ := interiorPatchDifference_longitudinal_cut f g a b B C D
    (fun s ↦ h (s,C) (Or.inr (Or.inr (Or.inl hC))))
    (fun s ↦ h (s,D) (Or.inr (Or.inr (Or.inr hD))))
  obtain ⟨P₃,h₃⟩ := interiorPatchDifference_transverse_cut f g a b C c D
    (fun t ↦ h (a,t) (Or.inl le_rfl)) (fun t ↦ h (b,t) (Or.inr (Or.inl le_rfl)))
  obtain ⟨P₄,h₄⟩ := interiorPatchDifference_transverse_cut f g a b c d D
    (fun t ↦ h (a,t) (Or.inl le_rfl)) (fun t ↦ h (b,t) (Or.inr (Or.inl le_rfl)))
  have hz₁ := interiorPatchDifference_eq_zero_of_agree f g hA (hC.trans (hcd.trans hD))
    (fun z hz ↦ h z (Or.inl hz.1.2))
  have hz₂ := interiorPatchDifference_eq_zero_of_agree f g hB (hC.trans (hcd.trans hD))
    (fun z hz ↦ h z (Or.inr (Or.inl hz.1.1)))
  have hz₃ := interiorPatchDifference_eq_zero_of_agree f g hab hC
    (fun z hz ↦ h z (Or.inr (Or.inr (Or.inl hz.2.2))))
  have hz₄ := interiorPatchDifference_eq_zero_of_agree f g hab hD
    (fun z hz ↦ h z (Or.inr (Or.inr (Or.inr hz.2.1))))
  refine ⟨P₁+P₂+P₃+P₄,?_⟩
  rw [map_add,map_add,map_add,h₁,h₂,h₃,h₄,hz₁,hz₂,hz₃,hz₄]
  abel

/-- Exact integral surgery of the actual labelled strip on a compact
interior rectangle. Its contribution is the absolute homology class
of the native small patch, not a class in a quotient killing spheres. -/
theorem interiorPatchDifference_excise_labelled (L : O → Set M) (lo hi : O)
    (f g : C(ℝ × ℝ,M)) {A a b B C c d D : ℝ}
    (hA : A ≤ a) (hab : a ≤ b) (hB : b ≤ B)
    (hC : C ≤ c) (hcd : c ≤ d) (hD : d ≤ D)
    (h : ∀ z : ℝ × ℝ, z.1 ≤ a ∨ b ≤ z.1 ∨ z.2 ≤ c ∨ d ≤ z.2 → f z = g z)
    (hf₀ : ∀ s, f (s,C) ∈ L lo) (hf₁ : ∀ s, f (s,D) ∈ L hi)
    (hg₀ : ∀ s, g (s,C) ∈ L lo) (hg₁ : ∀ s, g (s,D) ∈ L hi) :
    ∃ z : (Cₛ M).cycles 2, (Cₛ M).iCycles 2 z = interiorPatchDifference f g a b c d ∧
      patchRectangleClass L lo hi f A B C D hf₀ hf₁ -
        patchRectangleClass L lo hi g A B C D hg₀ hg₁ =
          PolygonClass.absolute L ((Cₛ M).homologyπ 2 z) := by
  obtain ⟨Z,hZ,hClass⟩ := interiorPatchDifference_absolute L lo hi f g A B C D
    (fun t ↦ h (A,t) (Or.inl hA)) (fun t ↦ h (B,t) (Or.inr (Or.inl hB)))
    (fun s ↦ h (s,C) (Or.inr (Or.inr (Or.inl hC))))
    (fun s ↦ h (s,D) (Or.inr (Or.inr (Or.inr hD)))) hf₀ hf₁ hg₀ hg₁
  obtain ⟨P,hP⟩ := interiorPatchDifference_excise f g hA hab hB hC hcd hD h
  have hBig : (Cₛ M).d 2 1 (interiorPatchDifference f g A B C D) = 0 := by
    rw [← hZ,← ModuleCat.comp_apply,iCycles_d]
    rfl
  have hComp : (Cₛ M).d 2 1 ((Cₛ M).d 3 2 P) = 0 := by
    rw [← ModuleCat.comp_apply,d_comp_d]
    rfl
  have hSmall : (Cₛ M).d 2 1 (interiorPatchDifference f g a b c d) = 0 := by
    rw [hP,map_sub,hBig,zero_sub] at hComp
    exact neg_eq_zero.mp hComp
  let z := (Cₛ M).cyclesMk (interiorPatchDifference f g a b c d) 1 (by simp) hSmall
  have hz : (Cₛ M).iCycles 2 z = interiorPatchDifference f g a b c d :=
    (Cₛ M).i_cyclesMk _ _ _ _
  refine ⟨z,hz,hClass.trans ?_⟩
  rw [Floer.V3.polygonClass_absolute_of_cycle L Z,
    Floer.V3.polygonClass_absolute_of_cycle L z,hZ,hz]
  let φ := labelledInclusion (TopCat.of M) L
  have hLift : (polygonComplex (TopCat.of M) L).d 3 2 (inrX φ 3 P) =
      inrX φ 2 ((Cₛ M).d 3 2 P) :=
    ConcreteCategory.congr_hom (inrX_d φ 3 2) _
  have hCycle := congrArg ((polygonComplex (TopCat.of M) L).pOpcycles 2) hLift
  rw [← ModuleCat.comp_apply,d_pOpcycles,hP,map_sub,map_sub] at hCycle
  simp only [PolygonClass.ofChains,map_zero,sub_zero]
  exact sub_eq_zero.mp hCycle.symm

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_excise_labelled
