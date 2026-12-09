module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorExciseCenteredConstant
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorSquareSphereClass

/-!
# Add the one actual supported interior sphere in the original strip group

Once the inside map is literally the supported sphere in the
positive centered reading, its contribution is forced to be the full
absolute sphere class in the original two-labelled group. No relative
class identity, evaluation identity or area identity is supplied.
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

/-- Actual full-rectangle signed class conservation for one supported
interior sphere, after the supported pinch and complementary filling.
The sphere uses the recorded affine coordinate in both original axes.
No ambient class identification is supplied as a premise. -/
theorem interior_patch_class_add_supported_native_sphere_of_centered_read
    (L : O → Set M) (lo hi : O) (f g : C(ℝ × ℝ,M))
    {A B C D x y r : ℝ} (hr : 0 < r)
    (hA : A ≤ x-r) (hB : x+r ≤ B) (hC : C ≤ y-r) (hD : y+r ≤ D)
    (hAgree : ∀ z : ℝ × ℝ,
      z.1 ≤ x-r ∨ x+r ≤ z.1 ∨ z.2 ≤ y-r ∨ y+r ≤ z.2 → f z = g z)
    (hf₀ : ∀ s, f (s,C) ∈ L lo) (hf₁ : ∀ s, f (s,D) ∈ L hi)
    (hg₀ : ∀ s, g (s,C) ∈ L lo) (hg₁ : ∀ s, g (s,D) ∈ L hi)
    (p : M) (sphere : C(OnePoint ℂ,M)) (hInf : sphere OnePoint.infty = p)
    (hExt : ∀ z : ℂ, 1 ≤ ‖z‖ → sphere z = p)
    (hR : ∀ z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r), g z = p)
    (hRead : ∀ z, centeredPhysicalRead f x y r z = sphere (centeredInteriorSquare z)) :
    patchRectangleClass L lo hi f A B C D hf₀ hf₁ =
      patchRectangleClass L lo hi g A B C D hg₀ hg₁ +
        PolygonClass.absolute L (ContinuousMap.singularHomologyMap ℤ 2 sphere equatorRiemannSphereClass) := by
  obtain ⟨z,hz',hcls⟩ := interiorPatchDifference_excise_centered_of_constant L lo hi f g
    hr hA hB hC hD hAgree hf₀ hf₁ hg₀ hg₁ p (fun z' hz' ↦ hR z' hz')
  let F := centeredPhysicalRead f x y r
  have hF : ∀ q, F q = sphere (centeredInteriorSquare q) := hRead
  have hAbs := supportedSphere_absoluteClass_eq_square_cycle sphere p hInf hExt F hF z hz'
  let cf := patchRectangleClass L lo hi f A B C D hf₀ hf₁
  let cg := patchRectangleClass L lo hi g A B C D hg₀ hg₁
  let cb := PolygonClass.absolute L (ContinuousMap.singularHomologyMap ℤ 2 sphere equatorRiemannSphereClass)
  have hDifference : cf-cg = cb := hcls.trans (congrArg (PolygonClass.absolute L) hAbs)
  show cf = cg+cb
  exact (sub_eq_iff_eq_add.1 hDifference).trans (add_comm _ _)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.interior_patch_class_add_supported_native_sphere_of_centered_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.interior_patch_class_add_supported_native_sphere_of_centered_read
