module

public import JainFirst.J0SplitDiscs
public import JainFirst.Floer.RoundDiscProductTangentFrame
import all JainFirst.Floer.RoundDiscProductTangentFrame
import all JainFirst.Floer.MinimalDiscSimplicity
import all JainFirst.J0SplitDiscs

/-! Read the actual product Cauchy–Riemann equation and actual variation
in the two original physical tangent frames. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

local notation "Iℂ" => 𝓘(ℝ, ℂ)

/-- The actual closed-source Cauchy–Riemann readout in the physical inverse
vertical frame, without choosing an auxiliary linearization. -/
def roundDiscPhysicalResidual (m : ℂ → M) (z : ℂ) (b : TangentSpace I (m z) ≃L[ℝ] E)
    (A : SmoothAlmostComplexStructure I M) : E :=
  b (mfderivWithin Iℂ I m closedDisc z ((tangentSpaceCastModel Iℂ z).symm Complex.I) -
    A (m z) (mfderivWithin Iℂ I m closedDisc z ((tangentSpaceCastModel Iℂ z).symm 1)))

/-- Factorwise residuals are exactly the geometric CR residual of the
physical product map in its actual product frame at every source point. -/
theorem roundDiscProductPhysicalResidual_apply
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure J N)
    (u : ℂ → M) (v : ℂ → N) (z : ℂ) (hz : z ∈ closedDisc)
    (a : TangentSpace I (u z) ≃L[ℝ] E) (b : TangentSpace J (v z) ≃L[ℝ] F)
    (hu : ContMDiffOn Iℂ I ∞ u closedDisc) (hv : ContMDiffOn Iℂ J ∞ v closedDisc) :
    roundDiscPhysicalResidual (I := I.prod J) (fun w ↦ (u w, v w)) z
      (roundDiscProductTangentFrame a b) (discProductStructure A B) =
      (roundDiscPhysicalResidual u z a A, roundDiscPhysicalResidual v z b B) := by
  have hD (c : TangentSpace Iℂ z) :
      mfderivWithin Iℂ (I.prod J) (fun w ↦ (u w, v w)) closedDisc z c =
        (mfderivWithin Iℂ I u closedDisc z c, mfderivWithin Iℂ J v closedDisc z c) := by
    rw [mfderivWithin_prodMk ((hu.mdifferentiableOn (by simp)) z hz)
      ((hv.mdifferentiableOn (by simp)) z hz) (uniqueMDiffOn_closedDisc z hz)]
    rfl
  simp only [roundDiscPhysicalResidual, hD, discProductStructure_apply, roundDiscProductTangentFrame_apply]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The physical state derivative in a product of the actual finite charts is
read by the same joint inverse vertical frame appearing in the section. -/
theorem roundDiscProductPhysicalVariation
    (u : ℝ → M) (v : ℝ → N)
    (a : TangentSpace I (u 0) ≃L[ℝ] E) (b : TangentSpace J (v 0) ≃L[ℝ] F)
    (ξ : E × F)
    (hu : HasMFDerivAt 𝓘(ℝ) I u 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (a.symm ξ.1)))
    (hv : HasMFDerivAt 𝓘(ℝ) J v 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm ξ.2))) :
    HasMFDerivAt 𝓘(ℝ) (I.prod J) (fun t ↦ (u t, v t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscProductTangentFrame a b).symm ξ)) := by
  have h := hu.prodMk hv
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight ((roundDiscProductTangentFrame a b).symm ξ)) =
      (((1 : ℝ →L[ℝ] ℝ).smulRight (a.symm ξ.1)).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm ξ.2))) := by
    apply ContinuousLinearMap.ext
    intro t
    rw [ContinuousLinearMap.smulRight_apply, roundDiscProductTangentFrame_symm_apply]
    rfl
  rw [he]
  exact h

end JainFirst.NativeInterface.V2
