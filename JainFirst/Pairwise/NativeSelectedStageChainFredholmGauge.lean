module

public import JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization

/-!
# Axial normalization preserves the actual absolute boundary angle

The endpoint unitaries extend to one compact axial gauge. Applying that same
gauge to both horizontal boundary frames contributes the same squared-determinant
angle to both; their signed difference is exactly unchanged. The actual tangent
planes are transported by the same gauge.
-/

@[expose] public noncomputable section

open Complex Matrix TauCeti
open scoped ContDiff Manifold unitInterval Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Native.StripAnalysis JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "side" d:max => (ite (d = true) (1 : I) 0)

/-- The two genuine endpoint normalizations extend axially over the square. -/
theorem exists_compactAxialGauge {n : ℕ} (B : Bool → U n) :
    ∃ C : C(I, U n), ∀ d : Bool, C (side d) = B d := by
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (B false) (B true)
  have hCc : Continuous C := continuous_induced_rng.2 hC.continuous
  let A : C(I, U n) := ⟨fun t ↦ C (4 * (t : ℝ) - 2), hCc.comp (by fun_prop)⟩
  refine ⟨A, fun d ↦ ?_⟩
  cases d
  · change C (4 * 0 - 2) = B false
    apply hCL
    norm_num
  · change C (4 * 1 - 2) = B true
    apply hCR
    norm_num

/-- Apply the common axial unitary after each actual boundary frame. -/
def axialBoundaryFrames {n : ℕ} (E : Bool → I → H n ≃L[ℂ] H n) (C : C(I, U n))
    (b : Bool) (t : I) : H n ≃L[ℂ] H n :=
  (E b t).trans (stripUnitaryComplexFrame (C t))

/-- The normalized boundary frames remain continuous in operator norm. -/
theorem continuous_axialBoundaryFrames {n : ℕ}
    (E : Bool → I → H n ≃L[ℂ] H n)
    (hE : ∀ b, Continuous fun t ↦ (E b t : H n →L[ℂ] H n)) (C : C(I, U n))
    (b : Bool) :
    Continuous fun t ↦ (axialBoundaryFrames E C b t : H n →L[ℂ] H n) :=
  (UnitaryGroup.continuous_toLinearIsometryEquiv.comp C.continuous).clm_comp (hE b)

/-- The literal original real plane is transported by the axial normalization. -/
theorem axialBoundaryFrames_plane {n : ℕ}
    (E : Bool → I → H n ≃L[ℂ] H n) (C : C(I, U n)) (b : Bool) (t : I) :
    (realSubspace (Fin n)).map
      ((axialBoundaryFrames E C b t).toLinearMap.restrictScalars ℝ) =
      ((realSubspace (Fin n)).map ((E b t).toLinearMap.restrictScalars ℝ)).map
        ((stripUnitaryComplexFrame (C t)).toLinearMap.restrictScalars ℝ) := by
  rw [← Submodule.map_comp]
  rfl

/-- The unchanged absolute signed boundary angle after geometric axial
normalization. There is no restriction on the two endpoint unitaries. -/
theorem complexBoundaryAngle_axial {n : ℕ}
    (E : Bool → I → H n ≃L[ℂ] H n)
    (hE : ∀ b, Continuous fun t ↦ (E b t : H n →L[ℂ] H n)) (C : C(I, U n)) :
    complexBoundaryAngle (axialBoundaryFrames E C) (continuous_axialBoundaryFrames E hE C) =
      complexBoundaryAngle E hE := by
  let A (t : I) := stripUnitaryComplexFrame (C t)
  have hA : Continuous fun t ↦ (A t : H n →L[ℂ] H n) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp C.continuous
  have hChange (b : Bool) :
      Circle.angleChange (complexBoundaryPhasePath (axialBoundaryFrames E C b)
        (continuous_axialBoundaryFrames E hE C b)) =
      Circle.angleChange (complexBoundaryPhasePath (E b) (hE b)) +
        Circle.angleChange (complexBoundaryPhasePath A hA) := by
    rw [← Circle.angleChange_mul]
    apply Circle.angleChange_congr
    intro t
    exact complexFrameSquaredPhase_trans (E b t) (A t)
  simp only [complexBoundaryAngle, hChange]
  ring

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
