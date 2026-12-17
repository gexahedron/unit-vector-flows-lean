module

public import JainFirst.NativeStripTimeCompactification
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.J0RiemannSphereIntegration
import all TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Closed-source graph equation for a native boundary puncture

Both graph components use the same within derivative. The compact horizontal
real axis can therefore be used at a closed half-plane edge without a
continuous extension through that edge.
-/

public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {u : ℂ → M} {z : ℂ} {S : Set ℂ}

omit [IsManifold I ∞ M] in
private theorem mfderivWithin_nativeStripGraph (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt Iℂ I u S z) (a : ℂ) :
    mfderivWithin Iℂ ((Iℂ).prod I) (fun q : ℂ ↦ ((q : S²), u q)) S z a =
      (a, mfderivWithin Iℂ I u S z a) := by
  have h := ((OnePoint.hasMFDerivAt_coe z).hasMFDerivWithinAt).prodMk hu.hasMFDerivWithinAt
  rw [h.mfderivWithin hS.uniqueMDiffWithinAt]
  rfl

/-- The closed-source graph equation is precisely the vertical native equation
at the retained time. This includes affine reflected upper-side coordinates. -/
theorem nativeStripGraphWithin_equation_iff [FiniteDimensional ℝ E]
    (D : StripData form) (τ : C^∞⟮Iℂ, S²; 𝓘(ℝ), ℝ⟯) {t : ℝ}
    (hτ : τ (z : S²) = t) (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt Iℂ I u S z) :
    mfderivWithin Iℂ ((Iℂ).prod I) (fun q : ℂ ↦ ((q : S²), u q)) S z Complex.I =
      nativeStripTimeGraphStructure D τ ((z : S²), u z)
        (mfderivWithin Iℂ ((Iℂ).prod I) (fun q : ℂ ↦ ((q : S²), u q)) S z (1 : ℂ)) ↔
      mfderivWithin Iℂ I u S z Complex.I =
        D.complexStructure.freezeSmooth t (u z) (mfderivWithin Iℂ I u S z (1 : ℂ)) := by
  rw [mfderivWithin_nativeStripGraph hS hu, mfderivWithin_nativeStripGraph hS hu,
    nativeStripTimeGraphStructure, SmoothAlmostComplexStructure.prodFamily_apply]
  change (Complex.I, mfderivWithin Iℂ I u S z Complex.I) =
    ((SmoothAlmostComplexStructure.ofComplexManifold ℂ S²) (z : S²) (1 : ℂ),
      nativeStripTimeGraphVertical D τ ((z : S²), u z) (mfderivWithin Iℂ I u S z (1 : ℂ))) ↔ _
  simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one,
    Prod.mk.injEq, true_and]
  rw [nativeStripTimeGraphVertical, hτ,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  rfl

/-- Area of the graph on a closed source is the sum of the fixed horizontal
source area and the actual native vertical area. -/
theorem nativeStripGraphWithin_areaDensity (hS : UniqueDiffWithinAt ℝ S z)
    (hu : MDifferentiableWithinAt Iℂ I u S z) :
    boundaryAreaDensity (OnePoint.fubiniStudyForm.prod form)
        (fun q : ℂ ↦ ((q : S²), u q)) S z =
      boundaryAreaDensity OnePoint.fubiniStudyForm ((↑) : ℂ → S²) S z +
        boundaryAreaDensity form u S z := by
  have h := (OnePoint.hasMFDerivAt_coe z).hasMFDerivWithinAt (s := S)
  simp only [boundaryAreaDensity, mfderivWithin_nativeStripGraph hS hu,
    SmoothTwoForm.eval₂_prod, h.mfderivWithin hS.uniqueMDiffWithinAt]
  rfl

end JainFirst.Floer
