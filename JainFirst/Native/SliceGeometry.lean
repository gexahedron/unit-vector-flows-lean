module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.SphereProductMaslovSections
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The unperturbed geometric data for the strip slice

The fixed structure is exactly the product structure used for the proved disc
potentials. Its coordinate action, tameness and invariance are derived from the
round-sphere coordinates. No regularity or count assertion is packaged as data.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The fixed complex structure on one round sphere, in the potential coordinates. -/
def sphereStructure : SmoothAlmostComplexStructure (𝓡 2) UnitSphere :=
  SmoothAlmostComplexStructure.pullback sphereDiffeomorph.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))

private theorem coordinates_derivative {ι : Type} [Fintype ι]
    (p : ι → UnitSphere) (v : TangentSpace (sphereProductModel ι) p) (i : ι) :
    mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
        (potentialSphereCoordinates ι) p v i =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm (p i) (v i) := by
  change mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
    (fun q : ι → UnitSphere ↦ fun j ↦ sphereDiffeomorph.symm (q j)) p v i = _
  rw [← pi_self_model ℝ ℂ ι]
  have hd (j : ι) : MDifferentiableAt (sphereProductModel ι) 𝓘(ℝ, ℂ)
      (fun q : ι → UnitSphere ↦ sphereDiffeomorph.symm (q j)) p :=
    (sphereDiffeomorph.symm.mdifferentiable (by simp) _).comp p
      (mdifferentiable_apply (i := j))
  rw [TauCeti.mfderiv_pi hd]
  change mfderiv (sphereProductModel ι) 𝓘(ℝ, ℂ)
    (sphereDiffeomorph.symm ∘ fun q : ι → UnitSphere ↦ q i) p v = _
  rw [mfderiv_comp p (sphereDiffeomorph.symm.mdifferentiable (by simp) _)
    (mdifferentiable_apply (i := i)), TauCeti.mfderiv_apply]
  rfl

/-- The actual `J₀` acts separately in each sphere tangent space. -/
theorem productStructure_apply {ι : Type} [Fintype ι]
    (p : ι → UnitSphere) (v : TangentSpace (sphereProductModel ι) p) (i : ι) :
    potentialProductStructure ι p v i = sphereStructure (p i) (v i) := by
  apply (sphereDiffeomorph.symm.isInvertible_mfderiv (by simp)).injective
  have h := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (potentialSphereCoordinates ι)
    (SmoothAlmostComplexStructure.ofComplexManifold (ι → ℂ) (ι → OnePoint ℂ)) p v
  have hi := congrFun h i
  rw [coordinates_derivative, SmoothAlmostComplexStructure.ofComplexManifold_apply] at hi
  change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) sphereDiffeomorph.symm (p i)
    (potentialProductStructure ι p v i) =
      Complex.I • (mfderiv (sphereProductModel ι) 𝓘(ℝ, ι → ℂ)
        (potentialSphereCoordinates ι) p v i) at hi
  rw [coordinates_derivative] at hi
  have hs := SmoothAlmostComplexStructure.mfderiv_pullback_apply sphereDiffeomorph.symm
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (p i) (v i)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hs
  exact hi.trans hs.symm

end JainFirst.Native.Slice
