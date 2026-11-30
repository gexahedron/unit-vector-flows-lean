module

public import JainFirst.Native.NativeAmbientCompanionFamily
public import JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeAmbientCompanionFamily
import all JainFirst.Native.NativeCompatibleCayleyFamily
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-! A companion family's normalized derivative is the exact ambient coefficient. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  (σ : SmoothTwoForm I M) (J : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "End" => (E →L[ℝ] E)

private theorem constantAmbientCayleyShift_eq_smul
    (χ : ℝ × A → ℝ) (B : A →L[ℝ] A) (b : ℝ) (q : ℝ × M) :
    (show End from constantAmbientCayleyShift σ J i normalize χ B b q) =
      (b * χ (q.1, i q.2)) • nativeCompatibleDirectionCLM σ J q.2
        (spatialRestrictEndomorphismCLM (I := I) i normalize q.2 B) := by
  unfold constantAmbientCayleyShift
  rw [← spatialRestrictEndomorphismCLM_apply, ← nativeCompatibleDirectionCLM_apply]
  simp only [map_smul]

/-- At the fixed valid base field the derivative of a genuine constant ambient
companion hits the prescribed direction, with the exact physical cutoff. -/
theorem fderiv_nativeAmbientCompanion_family
    (hσ : σ.IsNondegenerate) (q : ℝ × M) (C₀ : End)
    (h₀ : C₀.toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (χ : ℝ × A → ℝ) (B : A →L[ℝ] A)
    {r : ℝ} (d : ℝ) (hd : fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℝ) r) 0 d = 1)
    (pair : ℝ → StripData (I := I) (M := M) σ)
    (hExact : ∀ b, (show End from (pair b).complexStructure.tangentEndomorphism q) =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2)
        (C₀ + (show End from constantAmbientCayleyShift σ J i normalize χ B
          ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) q))) :
    let J' (b : ℝ) : End := (pair b).complexStructure.tangentEndomorphism q
    DifferentiableAt ℝ J' 0 ∧ fderiv ℝ J' 0 d =
      χ (q.1, i q.2) •
        fderiv ℝ (compatibleCayleyFormula (show End from J.toEndomorphism q.2)) C₀
          (nativeCompatibleDirectionCLM σ J q.2
            (spatialRestrictEndomorphismCLM (I := I) i normalize q.2 B)) := by
  let θ := OpenPartialHomeomorph.univBall (0 : ℝ) r
  let C (b : ℝ) : End := C₀ + (show End from constantAmbientCayleyShift σ J i normalize χ B (θ b) q)
  let D := nativeCompatibleDirectionCLM σ J q.2
    (spatialRestrictEndomorphismCLM (I := I) i normalize q.2 B)
  let A₀ : End := J.toEndomorphism q.2
  let read := (1 : ℝ →L[ℝ] ℝ).smulRight (χ (q.1, i q.2) • D)
  have hθSmooth : ContDiff ℝ 1 θ := OpenPartialHomeomorph.contDiff_univBall
  have hθ : DifferentiableAt ℝ θ 0 := hθSmooth.differentiable one_ne_zero 0
  have hθ₀ : θ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero .. 
  have hCeq (b : ℝ) : C b = C₀ + read (θ b) := by
    unfold C read
    rw [constantAmbientCayleyShift_eq_smul, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, smul_smul]
  have hC₀ : C 0 = C₀ := by
    rw [hCeq, hθ₀, map_zero, add_zero]
  have hCd : HasFDerivAt C (read.comp (fderiv ℝ θ 0)) 0 :=
    ((read.hasFDerivAt.comp 0 hθ.hasFDerivAt).const_add C₀).congr_of_eventuallyEq
      (Eventually.of_forall hCeq)
  have hu : IsUnit (1 - C₀) := by
    let _ : NormedAddCommGroup (TangentSpace I q.2) := cayleyTangentNorm q.2
    let _ : NormedSpace ℝ (TangentSpace I q.2) := inferInstanceAs (NormedSpace ℝ E)
    let _ : FiniteDimensional ℝ (TangentSpace I q.2) := inferInstanceAs (FiniteDimensional ℝ E)
    exact SymplecticForm.isUnit_one_sub_of_toLinearMap_mem_cayleyBall
      (SymplecticForm.compatibleCayleyBall_subset_cayleyBall h₀)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF : DifferentiableAt ℝ (compatibleCayleyFormula A₀) (C 0) := by
    rw [hC₀]
    have hFormula := SymplecticForm.contMDiffAt_mul_one_add_ringInverse (I := 𝓘(ℝ, End))
      (n := 1) (A := fun _ ↦ A₀) (C := id) contMDiffAt_const contMDiffAt_id hu
    exact hFormula.contDiffAt.differentiableAt one_ne_zero
  have hv := (hF.hasFDerivAt.comp 0 hCd).congr_of_eventuallyEq (Eventually.of_forall hExact)
  have he := DFunLike.congr_fun hv.fderiv d
  change _ = fderiv ℝ (compatibleCayleyFormula A₀) (C 0)
    (read (fderiv ℝ θ 0 d)) at he
  rw [hC₀, show fderiv ℝ θ 0 d = 1 from hd] at he
  exact ⟨hv.differentiableAt, by
    simpa [read, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def,
      D, map_smul] using he⟩

end JainFirst.Native.Slice.Block.F3
