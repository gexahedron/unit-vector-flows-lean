module

public import JainFirst.Floer.BoundaryScaleTransversePrism
public import JainFirst.Floer.V3.Cards.NormalizationWinding
public import Mathlib.Algebra.Homology.ConcreteCategory
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.RelativeEvaluationCore

/-!
# Absolute chain carried by an interior strip replacement

A compact interior modification creates an ambient two-cycle. When
subdividing, the unlabelled cut edges are not treated as a new Lagrangian
label. Their opposite triangles cancel for the actual two maps, and the
difference is taken in the original labelled polygon group.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Simplicial

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
attribute [local instance] moduleConvexSpace

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" M => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of M)) Zₘ

variable {M O : Type} [TopologicalSpace M]

def interiorPatchDifference (f g : C(ℝ × ℝ,M)) (a b c d : ℝ) : (Cₛ M).X 2 :=
  patchRectangleChain f a b c d - patchRectangleChain g a b c d

private def transPrism (f : C(ℝ × ℝ,M)) (a b c m d : ℝ) : (Cₛ M).X 3 :=
  affineChain f ![(a,c),(a,m),(a,d),(b,d)] -
    affineChain f ![(a,c),(a,m),(b,m),(b,d)] +
    affineChain f ![(a,c),(b,c),(b,m),(b,d)]

private def longPrism (f : C(ℝ × ℝ,M)) (a m b c d : ℝ) : (Cₛ M).X 3 :=
  -affineChain f ![(a,c),(m,c),(b,c),(b,d)] +
    affineChain f ![(a,c),(m,c),(m,d),(b,d)] -
    affineChain f ![(a,c),(a,d),(m,d),(b,d)]

private theorem transPrism_d (f : C(ℝ × ℝ,M)) (a b c m d : ℝ) :
    (Cₛ M).d 3 2 (transPrism f a b c m d) =
      patchRectangleChain f a b c d -
        (patchRectangleChain f a b c m + patchRectangleChain f a b m d) +
      (affineChain f ![(b,c),(b,m),(b,d)] - affineChain f ![(a,c),(a,m),(a,d)]) := by
  simp only [transPrism,patchRectangleChain,map_add,map_sub,d_affineChain_three]
  abel

private theorem longPrism_d (f : C(ℝ × ℝ,M)) (a m b c d : ℝ) :
    (Cₛ M).d 3 2 (longPrism f a m b c d) =
      patchRectangleChain f a b c d -
        (patchRectangleChain f a m c d + patchRectangleChain f m b c d) +
      (affineChain f ![(a,c),(m,c),(b,c)] - affineChain f ![(a,d),(m,d),(b,d)]) := by
  simp only [longPrism,patchRectangleChain,map_add,map_sub,map_neg,d_affineChain_three]
  abel

private theorem affine_firstConstant (f g : C(ℝ × ℝ,M)) (x : ℝ)
    (h : ∀ t, f (x,t) = g (x,t)) {n : ℕ} (v : Fin (n+1) → ℝ × ℝ)
    (hv : ∀ i, (v i).fst = x) : affineChain f v = affineChain g v := by
  unfold affineChain
  congr 1
  apply ContinuousMap.ext
  intro w
  let z := StdSimplex.affineMapMk v w
  have hz₁ : z.1 = x := by
    dsimp [z]
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype, Prod.fst_sum]
    simp only [Prod.smul_fst, hv, smul_eq_mul, ← Finset.sum_mul]
    have ht : ∑ i, w.weights i = 1 := by
      have h := w.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
      exact h
    rw [ht,one_mul]
  change f z = g z
  rw [show z = (x,z.2) from Prod.ext hz₁ rfl]
  exact h z.2

private theorem affine_secondConstant (f g : C(ℝ × ℝ,M)) (y : ℝ)
    (h : ∀ s, f (s,y) = g (s,y)) {n : ℕ} (v : Fin (n+1) → ℝ × ℝ)
    (hv : ∀ i, (v i).snd = y) : affineChain f v = affineChain g v := by
  unfold affineChain
  congr 1
  apply ContinuousMap.ext
  intro w
  let z := StdSimplex.affineMapMk v w
  have hz₂ : z.2 = y := by
    dsimp [z]
    rw [StdSimplex.affineMapMk_apply_eq_sum_of_fintype, Prod.snd_sum]
    simp only [Prod.smul_snd, hv, smul_eq_mul, ← Finset.sum_mul]
    have ht : ∑ i, w.weights i = 1 := by
      have h := w.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
      exact h
    rw [ht,one_mul]
  change f z = g z
  rw [show z = (z.1,y) from Prod.ext rfl hz₂]
  exact h z.1

/-- A horizontal cut introduces no spurious label: the two vertical
boundary triangles cancel for maps with the same vertical traces. -/
theorem interiorPatchDifference_transverse_cut
    (f g : C(ℝ × ℝ,M)) (a b c m d : ℝ)
    (hA : ∀ t, f (a,t) = g (a,t)) (hB : ∀ t, f (b,t) = g (b,t)) :
    ∃ P : (Cₛ M).X 3, (Cₛ M).d 3 2 P =
      interiorPatchDifference f g a b c d -
        (interiorPatchDifference f g a b c m + interiorPatchDifference f g a b m d) := by
  refine ⟨transPrism f a b c m d - transPrism g a b c m d,?_⟩
  rw [map_sub,transPrism_d,transPrism_d,show affineChain f ![(a,c),(a,m),(a,d)] =
    affineChain g ![(a,c),(a,m),(a,d)] from affine_firstConstant f g a hA ![(a,c),(a,m),(a,d)] (by intro i; fin_cases i <;> rfl),
    show affineChain f ![(b,c),(b,m),(b,d)] =
    affineChain g ![(b,c),(b,m),(b,d)] from affine_firstConstant f g b hB ![(b,c),(b,m),(b,d)] (by intro i; fin_cases i <;> rfl)]
  unfold interiorPatchDifference
  abel

/-- A longitudinal cut introduces no spurious label: the two horizontal
boundary triangles cancel when the actual maps agree on those traces. -/
theorem interiorPatchDifference_longitudinal_cut
    (f g : C(ℝ × ℝ,M)) (a m b c d : ℝ)
    (hC : ∀ s, f (s,c) = g (s,c)) (hD : ∀ s, f (s,d) = g (s,d)) :
    ∃ P : (Cₛ M).X 3, (Cₛ M).d 3 2 P =
      interiorPatchDifference f g a b c d -
        (interiorPatchDifference f g a m c d + interiorPatchDifference f g m b c d) := by
  refine ⟨longPrism f a m b c d - longPrism g a m b c d,?_⟩
  rw [map_sub,longPrism_d,longPrism_d,show affineChain f ![(a,c),(m,c),(b,c)] =
    affineChain g ![(a,c),(m,c),(b,c)] from affine_secondConstant f g c hC ![(a,c),(m,c),(b,c)] (by intro i; fin_cases i <;> rfl),
    show affineChain f ![(a,d),(m,d),(b,d)] =
    affineChain g ![(a,d),(m,d),(b,d)] from affine_secondConstant f g d hD ![(a,d),(m,d),(b,d)] (by intro i; fin_cases i <;> rfl)]
  unfold interiorPatchDifference
  abel

/-- When all four cut traces agree, the exact rectangle difference is
the inclusion of its ordinary absolute two-cycle. The boundary label
set is unchanged, so the later sphere insertion cannot be killed by an
artificial universal label. -/
theorem interiorPatchDifference_absolute (L : O → Set M) (lo hi : O)
    (f g : C(ℝ × ℝ,M)) (a b c d : ℝ)
    (hA : ∀ t, f (a,t) = g (a,t)) (hB : ∀ t, f (b,t) = g (b,t))
    (hC : ∀ s, f (s,c) = g (s,c)) (hD : ∀ s, f (s,d) = g (s,d))
    (hf₀ : ∀ s, f (s,c) ∈ L lo) (hf₁ : ∀ s, f (s,d) ∈ L hi)
    (hg₀ : ∀ s, g (s,c) ∈ L lo) (hg₁ : ∀ s, g (s,d) ∈ L hi) :
    ∃ z : (Cₛ M).cycles 2, (Cₛ M).iCycles 2 z = interiorPatchDifference f g a b c d ∧
      patchRectangleClass L lo hi f a b c d hf₀ hf₁ -
        patchRectangleClass L lo hi g a b c d hg₀ hg₁ =
        PolygonClass.absolute L ((Cₛ M).homologyπ 2 z) := by
  have hLoop (w : C(ℝ × ℝ,M)) :
      (Cₛ M).d 2 1 (patchRectangleChain w a b c d) =
        affineChain w ![(b,c),(b,d)] + affineChain w ![(a,c),(b,c)] -
          (affineChain w ![(a,d),(b,d)] + affineChain w ![(a,c),(a,d)]) := by
    simp only [patchRectangleChain,map_sub,d_affineChain_two]
    abel
  have hD₀ : (Cₛ M).d 2 1 (interiorPatchDifference f g a b c d) = 0 := by
    rw [interiorPatchDifference,map_sub,hLoop,hLoop,
      show affineChain f ![(a,c),(a,d)] = affineChain g ![(a,c),(a,d)] from
        affine_firstConstant f g a hA ![(a,c),(a,d)] (by intro i; fin_cases i <;> rfl),
      show affineChain f ![(b,c),(b,d)] = affineChain g ![(b,c),(b,d)] from
        affine_firstConstant f g b hB ![(b,c),(b,d)] (by intro i; fin_cases i <;> rfl),
      show affineChain f ![(a,c),(b,c)] = affineChain g ![(a,c),(b,c)] from
        affine_secondConstant f g c hC ![(a,c),(b,c)] (by intro i; fin_cases i <;> rfl),
      show affineChain f ![(a,d),(b,d)] = affineChain g ![(a,d),(b,d)] from
        affine_secondConstant f g d hD ![(a,d),(b,d)] (by intro i; fin_cases i <;> rfl),sub_self]
  let z := (Cₛ M).cyclesMk (interiorPatchDifference f g a b c d) 1 (by simp) hD₀
  have hz : (Cₛ M).iCycles 2 z = interiorPatchDifference f g a b c d :=
    (Cₛ M).i_cyclesMk _ _ _ _
  refine ⟨z,hz,?_⟩
  rw [Floer.V3.polygonClass_absolute_of_cycle L z,hz]
  have he₀ : traceBoundary L lo f c hf₀ = traceBoundary L lo g c hg₀ :=
    ContinuousMap.ext fun x ↦ Subtype.ext (hC x)
  have he₁ : traceBoundary L hi f d hf₁ = traceBoundary L hi g d hg₁ :=
    ContinuousMap.ext fun x ↦ Subtype.ext (hD x)
  simp only [patchRectangleClass,he₀,he₁,interiorPatchDifference,
    PolygonClass.ofChains,map_zero,sub_zero,map_sub]
  abel

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_transverse_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_transverse_cut

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_longitudinal_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_longitudinal_cut

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_absolute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interiorPatchDifference_absolute
