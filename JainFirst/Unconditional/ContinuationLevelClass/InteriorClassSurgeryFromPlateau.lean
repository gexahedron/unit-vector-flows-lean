module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClassOneSphereCore
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorPlateauPhysicalFills
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCenteredComplexRead

/-!
# An actual constant plateau yields the exact supported sphere surgery

For a physical circle of radius r and the square circumscribed about
that circle, a true constant annulus r ≤ |z−z₀| ≤ 2r contains all the
parts between them. The checked square excision therefore reads back
the actual complementary fill and original normalized cap, with no
independently chosen equality on the cuts.
-/

@[expose] public noncomputable section

open Complex Function Metric Set Topology TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {M O : Type} [TopologicalSpace M]

/-- The square and circle cuts are constructed on the exact same
positively rescaled original map. This includes the full original
two-labelled class identity with the actual supported sphere, and
keeps the original physical exterior pointwise. -/
theorem exists_actual_interior_sphere_class_surgery_of_plateau
    (L : O → Set M) (lo hi : O) (f : C(ℝ × ℝ,M))
    {A B C D x y r : ℝ} (hr : 0 < r)
    (hA : A ≤ x-r) (hB : x+r ≤ B) (hC : C ≤ y-r) (hD : y+r ≤ D)
    (hf₀ : ∀ s, f (s,C) ∈ L lo) (hf₁ : ∀ s, f (s,D) ∈ L hi)
    (p : M) (hPlateau : ∀ z : ℝ × ℝ, ‖nativeCircleRead x y r z‖ ∈ Icc (1:ℝ) 2 → f z = p) :
    ∃ g : C(ℝ × ℝ,M), ∃ sphere : C(OnePoint ℂ,M),
      (∀ z : ℝ × ℝ, 1 ≤ ‖nativeCircleRead x y r z‖ → g z = f z) ∧
      (∀ z : ℝ × ℝ, ‖nativeCircleRead x y r z‖ ≤ 1 → g z = p) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → sphere z = f (nativeCircleWrite x y r z)) ∧
      sphere OnePoint.infty = p ∧ (∀ z : ℂ, 1 ≤ ‖z‖ → sphere z = p) ∧
      ∃ hg₀ : ∀ s, g (s,C) ∈ L lo, ∃ hg₁ : ∀ s, g (s,D) ∈ L hi,
        patchRectangleClass L lo hi f A B C D hf₀ hf₁ =
          patchRectangleClass L lo hi g A B C D hg₀ hg₁ +
            PolygonClass.absolute L (ContinuousMap.singularHomologyMap ℤ 2 sphere equatorRiemannSphereClass) := by
  obtain ⟨g,sphere,hExterior,hInterior,hSphereIn,hInf,hSphereOut,hAgree,hBoxG,hBoxF⟩ :=
    exists_native_physical_plateau_fills f hr p hPlateau
  have hg₀ (s : ℝ) : g (s,C) ∈ L lo :=
    hAgree (s,C) (Or.inr (Or.inr (Or.inl hC))) ▸ hf₀ s
  have hg₁ (s : ℝ) : g (s,D) ∈ L hi :=
    hAgree (s,D) (Or.inr (Or.inr (Or.inr hD))) ▸ hf₁ s
  have hRead (q : unitInterval × unitInterval) :
      centeredPhysicalRead f x y r q = sphere (centeredInteriorSquare q) :=
    native_supported_sphere_reads_physical_axis (x := x) (y := y) hr
      (native_axisCoord_bounds q.1.property) (native_axisCoord_bounds q.2.property)
      f (fun z : ℂ ↦ sphere z) hBoxF
  exact ⟨g,sphere,hExterior,hInterior,hSphereIn,hInf,hSphereOut,hg₀,hg₁,
    interior_patch_class_add_supported_native_sphere_of_centered_read
      L lo hi f g hr hA hB hC hD hAgree hf₀ hf₁ hg₀ hg₁ p sphere hInf hSphereOut hBoxG hRead⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_actual_interior_sphere_class_surgery_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_actual_interior_sphere_class_surgery_of_plateau
