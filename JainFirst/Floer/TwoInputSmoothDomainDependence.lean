module

public import JainFirst.Floer.QuadrilateralBlendedSmooth
public import JainFirst.Floer.V4.QuadrilateralInteriorModels

/-! The interpolated literal geometry supplies the normalized four-mark V4 model. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The two sewing collars and their interpolation give the literal joint-smoothness
premise for same-arity four-mark convergence. -/
theorem smoothTwoInputFloerGeometry_quadrilateralSmoothDomainDependence
    (P : O → O → StripData form) (Z : Fin 4 → O) (J : SmoothAlmostComplexStructure I M)
    (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2) :
    QuadrilateralSmoothDomainDependence (smoothTwoInputFloerGeometry P J hJ degree) Z := by
  have h := smoothTwoInputFloerGeometry_quadrilateral_joint P Z J hJ degree
  dsimp only at h
  refine quadrilateralSmoothDomainDependence_of_constant_structure _ Z J ?_ ⟨?_, ?_⟩ h.2
  · intro θ _ z _
    rw [smoothTwoInputFloerGeometry_quadrilateral, twoInputBlendedNormalizedPolygonData_structure]
  · simpa only [PolygonData.hamiltonianForm_apply, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
      using h.1 (1 : ℂ)
  · simpa only [PolygonData.hamiltonianForm_apply, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      using h.1 Complex.I

end JainFirst.Floer.V4
