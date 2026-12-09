module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryFrames

/-!
# Physical boundary planes and angles in the native determinant model

The fixed Euclidean-to-native model change and a constant real-form reference
change preserve each actual lower-minus-upper angle. The transformed boundary
frames map to precisely the original lower and upper brane tangent planes in
the extending native frame.
-/

@[expose] public noncomputable section

open Bundle Complex Manifold Matrix Set TauCeti
open scoped ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

open Floer Floer.V4 Floer.V4.StripProductTransport Native.StripAnalysis
open NativeSelectedStageChainFredholm TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section Angles

variable {F K : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Conjugating one whole boundary pair leaves its actual angle unchanged. -/
theorem boundaryAngle_conjugate (a : F ≃L[ℂ] K) (A : Bool → I → F ≃L[ℂ] F)
    (hA : ∀ b, Continuous fun s ↦ (A b s : F →L[ℂ] F)) :
    boundaryAngle (fun b t ↦ complexFrameConjugate a (A b t))
        (fun b ↦ continuous_complexFrameConjugate a (A b) (hA b)) = boundaryAngle A hA := by
  unfold boundaryAngle
  congr 1 <;> apply congrArg circlePathAngle <;> apply ContinuousMap.ext <;> intro t <;>
    exact complexFrameSquaredPhase_conjugate a _

/-- One fixed reference real form changes no swept boundary angle. -/
theorem boundaryAngle_constReference (Q₀ : F ≃L[ℂ] F) (A : Bool → I → F ≃L[ℂ] F)
    (hA : ∀ b, Continuous fun s ↦ (A b s : F →L[ℂ] F))
    (hA' : ∀ b, Continuous fun s ↦ ((Q₀.trans (A b s)) : F →L[ℂ] F)) :
    boundaryAngle (fun b t ↦ Q₀.trans (A b t)) hA' = boundaryAngle A hA := by
  let p (b : Bool) : C(I, Circle) :=
    ⟨fun s ↦ complexFrameSquaredPhase (A b s), (hA b).normalizedDet.pow 2⟩
  have he (b : Bool) :
      (⟨fun s ↦ complexFrameSquaredPhase (Q₀.trans (A b s)), (hA' b).normalizedDet.pow 2⟩ : C(I, Circle)) =
        ContinuousMap.const I (complexFrameSquaredPhase Q₀) * p b := by
    apply ContinuousMap.ext
    intro t
    exact complexFrameSquaredPhase_trans Q₀ (A b t)
  unfold boundaryAngle
  rw [he false, he true, circlePathAngle_mul, circlePathAngle_mul,
    circlePathAngle_const, zero_add, zero_add]

end Angles

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "ℱ" => D → ℂ
local notation "H" => EuclideanSpace ℂ (Fin (dimension (E := E) + 1))
local notation "Square" => ChordInterval × ChordInterval
local notation "edge" b:max => mixedStageRelativeEdge b

variable {data : JainFirst.Floer.StripData (JainFirst.Floer.sphereProductForm (Dart E))}
  {stage : Finset E} {input output : mixedStageChord G data stage}
  (u : Strip data input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  (R : BoundaryReadout G φ axes u T) (a : EuclideanSpace ℂ (Fin (dimension (E := E) + 1)) ≃L[ℂ] (Dart E → ℂ))
  (Q₀ : (Dart E → ℂ) ≃L[ℂ] (Dart E → ℂ))

include G φ axes u T R a Q₀

/-- Actual normalized boundary frames in the native determinant reference. -/
def nativeBoundary (b : Bool) (t : ChordInterval) : ℱ ≃L[ℂ] ℱ :=
  Q₀.trans (complexFrameConjugate a (R.boundary b t))

theorem nativeBoundary_continuous (b : Bool) :
    Continuous fun t ↦ (nativeBoundary G φ axes u T R a Q₀ b t : ℱ →L[ℂ] ℱ) := by
  change Continuous fun t ↦ (complexFrameConjugate a (R.boundary b t) : ℱ →L[ℂ] ℱ).comp
    (Q₀ : ℱ →L[ℂ] ℱ)
  exact (continuous_complexFrameConjugate a (R.boundary b) (R.continuous_boundary b)).clm_comp continuous_const

/-- The measured physical angle is exactly preserved in the native model. -/
theorem nativeBoundary_angle :
    boundaryAngle (nativeBoundary G φ axes u T R a Q₀)
      (nativeBoundary_continuous G φ axes u T R a Q₀) = R.angle := by
  change boundaryAngle (fun b t ↦ Q₀.trans (complexFrameConjugate a (R.boundary b t))) _ = R.angle
  rw [boundaryAngle_constReference Q₀ _
    (fun b ↦ continuous_complexFrameConjugate a (R.boundary b) (R.continuous_boundary b))]
  rw [boundaryAngle_conjugate a R.boundary R.continuous_boundary]
  rfl

/-- The actual analytic plane, in its actual extending frame, is the tangent
plane of the original labelled native brane. -/
theorem nativeBoundary_plane
    (hQ : (sphereProductComplexRealReference D).map (Q₀.toLinearMap.restrictScalars ℝ) =
      (realSubspace (Fin (dimension (E := E) + 1))).map (a.toLinearMap.restrictScalars ℝ))
    (b : Bool) (s : ℝ) :
    ((sphereProductComplexRealReference D).map
        ((nativeBoundary G φ axes u T R a Q₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
      ((nativeFrame G φ axes u T R a (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ) =
      mixedStageComplexTangentPlane G φ (if b then some stage else none)
        ⟨u.map (stripParameter s, edge b),
          mixedStageRelativeSupport G (MixedStageCompatibleCoreMap.ofStrip G u) b (stripParameter s)⟩ := by
  let q : Square := (stripParameter s, edge b)
  let Φ := mixedStageRelativeComplexFrame G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
    (nativeCoordinates G φ axes u T R a) (nativeCoordinates_complex G φ axes u T R a)
  have heMap (P : Submodule ℝ Fibre) :
      (P.map R.coords.toLinearMap).map (a.toLinearMap.restrictScalars ℝ) =
        P.map (nativeCoordinates G φ axes u T R a).toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  have hcomp : ((nativeFrame G φ axes u T R a q).toLinearMap.restrictScalars ℝ).comp
      ((nativeGauge G φ axes u T R a q).toLinearMap.restrictScalars ℝ) =
      (Φ q).toLinearMap.restrictScalars ℝ := by
    apply LinearMap.ext
    intro x
    change Φ q ((nativeGauge G φ axes u T R a q).symm (nativeGauge G φ axes u T R a q x)) = Φ q x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [nativeBoundary, complexFramePlane_trans, hQ, complexFrameConjugate_plane, R.plane]
  rw [← complexFrameConjugate_plane a (stripUnitaryComplexFrame (R.axial (stripParameter s))), heMap]
  change (((mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T b s).map
      (nativeCoordinates G φ axes u T R a).toLinearMap).map
        ((nativeGauge G φ axes u T R a q).toLinearMap.restrictScalars ℝ)).map
          ((nativeFrame G φ axes u T R a q).toLinearMap.restrictScalars ℝ) = _
  rw [← Submodule.map_comp, hcomp]
  exact mixedStageRelativeComplexFrame_map_plane G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T
    (nativeCoordinates G φ axes u T R a) (nativeCoordinates_complex G φ axes u T R a) b s

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
