module

public import JainFirst.Native.NativeRelativeHilbertFamily
public import JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.NativeCompatibleDirections
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-! The genuine parameter derivative of the chosen compatible relative family. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 145000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "End" => (E →L[ℝ] E)
local notation "AmbientEnd" => (A →L[ℝ] A)
local notation "Λ" => HilbertParameters

/-- The actual fibre projection is bounded linear in the varying ambient field coefficient. -/
def nativeCompatibleDirectionCLM (x : M) : End →L[ℝ] End :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B ↦ nativeCompatibleDirection σ J x B
      map_add' := by
        intro A B
        ext v
        simp [nativeCompatibleDirection, nativeSymplecticSkewSum,
          ContinuousLinearMap.comp_apply,
          add_assoc, add_left_comm, add_comm]
      map_smul' := by
        intro c A
        ext v
        simp [nativeCompatibleDirection, nativeSymplecticSkewSum,
          ContinuousLinearMap.comp_apply, smul_add] }

theorem nativeCompatibleDirectionCLM_apply (x : M) (B : End) :
    nativeCompatibleDirectionCLM σ J x B = nativeCompatibleDirection σ J x B := by
  unfold nativeCompatibleDirectionCLM
  rfl

private def hilbertAmbientEvaluation (K : Compacts (ℝ × A)) (q : ℝ × A) : Λ →L[ℝ] AmbientEnd :=
  (BoundedContinuousFunction.evalCLM ℝ q).comp
    ((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ).comp (smoothAmbientHilbertMap K))

/-- This derivative uses the same cutoff and Hilbert dictionary in the
actual compatible family, with the radial ball derivative kept explicit. -/
theorem fderiv_nativeRelativeHilbert_family
    (hσ : σ.IsNondegenerate)
    (K : Compacts (ℝ × A)) (χ : ℝ × A → ℝ) (r : ℝ)
    (pair : Λ → StripData (I := I) (M := M) σ) (q : ℝ × M)
    (hBall : ∀ param,
      (nativeRelativeHilbertCoefficient σ J i normalize K χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) param) q).toLinearMap ∈
        (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hExact : ∀ param, (show End from (pair param).complexStructure.tangentEndomorphism q) =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        (nativeRelativeHilbertCoefficient σ J i normalize K χ
          ((OpenPartialHomeomorph.univBall (0 : Λ) r) param) q))
    (param v : Λ) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let C (b : Λ) : End := nativeRelativeHilbertCoefficient σ J i normalize K χ b q
    let J' (b : Λ) : End := (pair b).complexStructure.tangentEndomorphism q
    DifferentiableAt ℝ J' param ∧ fderiv ℝ J' param v =
      fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) (C (θ param))
        (C (fderiv ℝ θ param v)) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let C (b : Λ) : End := nativeRelativeHilbertCoefficient σ J i normalize K χ b q
  let read := hilbertAmbientEvaluation K (q.1, i q.2)
  let R := spatialRestrictEndomorphismCLM (I := I) i normalize q.2
  let P := nativeCompatibleDirectionCLM σ J q.2
  let L := P.comp (R.comp (χ (q.1, i q.2) • read))
  have hL (b : Λ) : L b = C b := by
    unfold L C
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    rfl
  have hθ : ContDiff ℝ ∞ θ := OpenPartialHomeomorph.contDiff_univBall
  let A₀ : End := J.toEndomorphism q.2
  have hu : IsUnit (1 - C (θ param)) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall (hBall param))
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF : DifferentiableAt ℝ (compatibleCayleyFormula A₀) (C (θ param)) := by
    have hFormula := SymplecticForm.contMDiffAt_mul_one_add_ringInverse (I := 𝓘(ℝ, End))
      (n := 1) (A := fun _ ↦ A₀) (C := id) contMDiffAt_const contMDiffAt_id hu
    exact hFormula.contDiffAt.differentiableAt one_ne_zero
  have hF' : DifferentiableAt ℝ (compatibleCayleyFormula A₀) (L (θ param)) := by
    rw [hL]
    exact hF
  have hD := hF'.hasFDerivAt.comp param
    (L.hasFDerivAt.comp param (hθ.differentiable (by simp) param).hasFDerivAt)
  have hMap : (compatibleCayleyFormula A₀ ∘ (L ∘ θ)) =
      fun b ↦ (show End from (pair b).complexStructure.tangentEndomorphism q) := by
    funext b
    change compatibleCayleyFormula A₀ (L (θ b)) = _
    rw [hL]
    exact (hExact b).symm
  change HasFDerivAt (compatibleCayleyFormula A₀ ∘ (L ∘ θ)) _ param at hD
  rw [hMap] at hD
  have he := DFunLike.congr_fun hD.fderiv v
  exact ⟨hD.differentiableAt, by simpa only [ContinuousLinearMap.comp_apply, hL] using he⟩

end JainFirst.Native.Slice.Block.F3
