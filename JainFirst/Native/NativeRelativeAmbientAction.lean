module

public import JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientEndomorphism
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-! Pointwise richness of the actual ambient-compatible parameter action. -/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 135000

variable {E H M A V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
  (i : M → A) (normalize : A → M)

local notation "End" => (E →L[ℝ] E)

/-- Restrict the ambient perturbation, project to compatible Cayley
directions, differentiate the true inverse Cayley chart, apply to the
transverse velocity, and read in the actual frame. -/
def nativeCompatibleAmbientAction (x : M) (C : End) (w : E) (frame : E →L[ℝ] V) :
    (A →L[ℝ] A) →L[ℝ] V :=
  frame.comp ((ContinuousLinearMap.apply ℝ E w).comp
    ((fderiv ℝ (compatibleCayleyFormula (show End from J₀.toEndomorphism x)) C).comp
      ((nativeCompatibleDirectionCLM σ J₀ x).comp
        (spatialRestrictEndomorphismCLM (I := I) i normalize x))))

variable {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
  (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)

include hU hi hN hdom hleft in
/-- At every nonzero actual transverse velocity, the pointwise ambient action
is onto. Thus a genuine free-region bump can test every continuous cokernel. -/
theorem surjective_nativeCompatibleAmbientAction
    (hσ : σ.IsNondegenerate) (x : M)
    (hJ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (C : End) (hC : C.toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x))
    (w : E) (hw : w ≠ 0) (frame : E ≃L[ℝ] V) :
    Surjective (nativeCompatibleAmbientAction σ J₀ i normalize x C w frame.toContinuousLinearMap) := by
  let sigmaX : SymplecticForm E := hσ.symplecticFormAt x
  let j : AlmostComplexStructure E := J₀.almostComplexStructureAt x
  have h₀ : sigmaX.Compatible j := hJ
  have hC₀ : C.toLinearMap ∈ sigmaX.compatibleCayleyBall j := hC
  let J := (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC₀⟩).val
  have hJc : sigmaX.Compatible J := (h₀.compatibleCayleyEquiv.symm ⟨C.toLinearMap, hC₀⟩).property
  have hRef : LinearMap.toContinuousLinearMap j.toLinearMap = J₀.toEndomorphism x := by
    rw [LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
    exact SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap J₀ x
  intro v
  obtain ⟨Y, hY, hYw⟩ := hJc.exists_mem_compatibleTangentSpace_apply_eq hw (frame.symm v)
  let Yc : End := LinearMap.toContinuousLinearMap Y
  have hYc : Yc.toLinearMap ∈ sigmaX.compatibleTangentSpace J := hY
  let B := Ring.inverse ((LinearMap.toContinuousLinearMap J.toLinearMap : End) +
      LinearMap.toContinuousLinearMap j.toLinearMap) * Yc * (1 - C)
  obtain ⟨hB, hDeriv⟩ := compatibleCayley_tangentLift h₀ C hC₀ Yc hYc
  change B ∈ compatibleCayleyDirections sigmaX j at hB
  change fderiv ℝ (compatibleCayleyFormula (LinearMap.toContinuousLinearMap j.toLinearMap)) C B =
    Yc at hDeriv
  rw [hRef] at hDeriv
  obtain ⟨hBt, hBs⟩ := mem_compatibleCayleyDirections.1 hB
  have hBphys : B.toLinearMap ∈ sigmaX.compatibleTangentSpace j :=
    (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hBt).2 hBs
  let Bquarter : End := (1 / 4 : ℝ) • B
  have hQuarter : Bquarter.toLinearMap ∈ sigmaX.compatibleTangentSpace j :=
    (sigmaX.compatibleTangentSpace j).smul_mem (1 / 4 : ℝ) hBphys
  have hProject : nativeCompatibleDirectionCLM σ J₀ x Bquarter = B := by
    rw [nativeCompatibleDirectionCLM_apply, nativeCompatibleDirection_of_mem σ J₀ hσ x Bquarter hQuarter]
    change (4 : ℝ) • ((1 / 4 : ℝ) • B) = B
    rw [smul_smul]
    norm_num
  let field (_q : ℝ × M) : TangentSpace I _q.2 →L[ℝ] TangentSpace I _q.2 := Bquarter
  let a := spatialAmbientEndomorphism (I := I) i normalize field (0, i x)
  have hRestrict : spatialRestrictEndomorphismCLM (I := I) i normalize x a = Bquarter := by
    rw [spatialRestrictEndomorphismCLM_apply]
    exact spatialRestrictEndomorphism_spatialAmbientEndomorphism i normalize hU hi hN hdom hleft field 0 x
  refine ⟨a, ?_⟩
  unfold nativeCompatibleAmbientAction
  simp only [ContinuousLinearMap.comp_apply, hRestrict, hProject, hDeriv,
    ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe]
  change frame (Y w) = v
  rw [hYw, frame.apply_symm_apply]

end JainFirst.Native.Slice.Block.F3
