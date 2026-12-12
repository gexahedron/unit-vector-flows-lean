module

public import JainFirst.Unconditional.FixedContinuationChain.FaceSquare
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeBodyLoopShearTransport

/-! A frame homotopy changes the horizontal angle by the difference of the
two sweeps on its vertical edges. Each such sweep is intrinsic to the
pair of moving planes up to a single common complex change of frame. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

variable {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "RealV" => realSubspace (Fin n)
local notation "CF" => V ≃L[ℂ] V

theorem angle_of_common_change
    (A B : Bool → I → CF) (hA : ∀ b, Continuous fun t ↦ (A b t : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V))
    (U : CF) (hU : ∀ b t, (((RealV).map ((A b t).toLinearMap.restrictScalars ℝ))).map (U.toLinearMap.restrictScalars ℝ) =
      ((RealV).map ((B b t).toLinearMap.restrictScalars ℝ))) :
    complexBoundaryAngle A hA = complexBoundaryAngle B hB := by
  have hR : IsComplexRealForm RealV := isMaximalTotallyReal_realSubspace
  have he (b : Bool) :
      circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (B b t), (hB b).normalizedDet.pow 2⟩ =
        circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (A b t), (hA b).normalizedDet.pow 2⟩ := by
    apply circlePathAngle_mul_const _ (complexFrameSquaredPhase U)
    intro t
    change complexFrameSquaredPhase (B b t) =
      complexFrameSquaredPhase (A b t) * complexFrameSquaredPhase U
    rw [← complexFrameSquaredPhase_trans]
    apply complexFrameSquaredPhase_eq_of_plane hR
    exact (hU b t).symm.trans (complexFramePlane_trans RealV (A b t) U).symm
  rw [complexBoundaryAngle_eq_circlePathAngle,complexBoundaryAngle_eq_circlePathAngle,he,he]

theorem angle_of_same_planes
    (A B : Bool → I → CF) (hA : ∀ b, Continuous fun t ↦ (A b t : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V))
    (he : ∀ b t, ((RealV).map ((A b t).toLinearMap.restrictScalars ℝ)) = ((RealV).map ((B b t).toLinearMap.restrictScalars ℝ))) :
    complexBoundaryAngle A hA = complexBoundaryAngle B hB := by
  apply angle_of_common_change A B hA hB (ContinuousLinearEquiv.refl ℂ V)
  intro b t
  change (((RealV).map ((A b t).toLinearMap.restrictScalars ℝ))).map (LinearMap.id : V →ₗ[ℝ] V) = _
  rw [Submodule.map_id,he]

theorem angle_balance
    (B : Bool → I × I → CF) (hB : ∀ b, Continuous fun p ↦ (B b p : V →L[ℂ] V)) :
    let horizontal (τ : I) := complexBoundaryAngle (fun b t ↦ B b (τ,t))
      (fun b ↦ (hB b).comp (continuous_const.prodMk continuous_id))
    let vertical (t : I) := complexBoundaryAngle (fun b τ ↦ B b (τ,t))
      (fun b ↦ (hB b).comp (continuous_id.prodMk continuous_const))
    horizontal 1 - horizontal 0 = vertical 1 - vertical 0 := by
  intro horizontal vertical
  let z (b : Bool) : C(I × I,Circle) :=
    ⟨fun q ↦ complexFrameSquaredPhase (B b q),(hB b).normalizedDet.pow 2⟩
  let f (b : Bool) (τ : I) := circlePathAngle
    ((z b).comp ⟨fun t ↦ (τ,t),continuous_const.prodMk continuous_id⟩)
  let g (b : Bool) (t : I) := circlePathAngle
    ((z b).comp ⟨fun τ ↦ (τ,t),continuous_id.prodMk continuous_const⟩)
  have he (b : Bool) : f b 1 - f b 0 = g b 1 - g b 0 := circleSquare_prism_balance (z b)
  have hh (t) : horizontal t = f false t - f true t :=
    complexBoundaryAngle_eq_circlePathAngle _ _
  have hv (t) : vertical t = g false t - g true t :=
    complexBoundaryAngle_eq_circlePathAngle _ _
  rw [hh,hh,hv,hv]
  linarith [he false,he true]

end JainFirst.Unconditional.FixedContinuationChain
