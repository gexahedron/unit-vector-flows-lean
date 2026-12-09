module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactCayleyFamily
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-! Exact parameter differentiation at any valid coefficient, with the
original offset from the native base and the ball reparametrization. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Λ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Λ] [InnerProductSpace ℝ Λ]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "End" => E →L[ℝ] E

/-- Differentiate the literal target endomorphism at any parameter of
the family. The reference Cayley offset is not silently discarded, and
both the coefficient action and the ball derivative appear exactly. -/
theorem hasFDerivAt_nativeCayleyParameterFamily_at
    (hσ : σ.IsNondegenerate) (q : ℝ × M) (C₀ : End) (L : Λ →L[ℝ] End)
    (r : ℝ) (pair : Λ → StripData σ) (a : Λ)
    (hBall : (C₀ + L ((OpenPartialHomeomorph.univBall (0 : Λ) r) a)).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hExact : ∀ b, (show End from (pair b).complexStructure.tangentEndomorphism q) =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        (C₀ + L ((OpenPartialHomeomorph.univBall (0 : Λ) r) b))) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C := C₀ + L (θ a)
    HasFDerivAt (fun b ↦ (show End from (pair b).complexStructure.tangentEndomorphism q))
      ((fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) C).comp
        (L.comp (fderiv ℝ θ a))) a := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let C := C₀ + L (θ a)
  let A₀ : End := J.toEndomorphism q.2
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  have hu : IsUnit (1 - C) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hBall)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF : DifferentiableAt ℝ (compatibleCayleyFormula A₀) C := by
    have hFormula := SymplecticForm.contMDiffAt_mul_one_add_ringInverse (I := 𝓘(ℝ, End))
      (n := 1) (A := fun _ ↦ A₀) (C := id) contMDiffAt_const contMDiffAt_id hu
    exact hFormula.contDiffAt.differentiableAt one_ne_zero
  have hD := hF.hasFDerivAt.comp a
    ((L.hasFDerivAt.comp a (hθ.differentiable (by simp) a).hasFDerivAt).const_add C₀)
  exact hD.congr_of_eventuallyEq (Eventually.of_forall hExact)

end JainFirst.Native.Slice.Block.F3
