module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
public import JainFirst.Pairwise.MixedStageSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube

/-!
# The actual mixed-stage moving boundary planes

The lower trace is read from the genuine vertex brane. The upper trace is
read after following the actual time-one height rotation into the
intermediate-stage brane. In the compactified spatial fibre these very
planes are sent into their literal supports, not surrogate product labels.
-/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable (a : Dart E → Vec3)
local notation "A" => mixedStageRoundData a
variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "U" => u.straightened a
local notation "R" => (fun d : D ↦ sphereHeightRotation (a d) 1)

/-- Return the physical boundary point of the original strip, in the correct
Hamiltonian frame for that side. -/
def mixedStageCompatibleCoreSpatialEdgePoint (side : Bool) (s : ℝ) : P :=
  if side then TiltedTorus.productRotation R (U (stripParameter s, chordFinish))
  else U (stripParameter s, chordStart)

omit [Fintype V] [DecidableEq E] in
private theorem mixedStageCompatibleCoreSpatialEdgePoint_upperRotation :
    chordFlow (I := Iₛ) (M := P) A 0 1 = TiltedTorus.productRotation R := by
  rw [mixedStage_chordFlow_eq_axisRotation]
  simp only [graphAxisRotation, toLp_ofLp]

theorem mixedStageCompatibleCoreSpatialEdgePoint_support (side : Bool) (s : ℝ) :
    mixedStageCompatibleCoreSpatialEdgePoint G a u side s ∈ (mixedStageBoundaryBrane G φ stage side).support := by
  cases side
  · change U (stripParameter s, chordStart) ∈ (B₀).support
    rw [graphBranes_support]
    exact u.straightened_atLower a (stripParameter s)
  · change TiltedTorus.productRotation R (U (stripParameter s, chordFinish)) ∈
      (nativeStageBrane stage).support
    rw [nativeStageBrane_support, ← mixedStageCompatibleCoreSpatialEdgePoint_upperRotation a]
    exact u.straightened_atUpper a (stripParameter s)

variable (T : StripProductTransport (u.straightened a))

/-- The actual frame uses the differential of the original time-one map at
the top and the unaltered straightening frame at the bottom. -/
def mixedStageCompatibleCoreSpatialEdgeFrame (side : Bool) (s : ℝ) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (mixedStageCompatibleCoreSpatialEdgePoint G a u side s) := by
  cases side
  · exact T.tangentFromModel (stripParameter s, chordStart)
  · exact (T.tangentFromModel (stripParameter s, chordFinish)).trans
      ((TiltedTorus.productRotation R).mfderivToContinuousLinearEquiv (by simp)
        (U (stripParameter s, chordFinish)))

/-- The actual curved boundary condition in the native completed model space. -/
def mixedStageCompatibleCoreSpatialPlanes (side : Bool) (s : ℝ) : Submodule ℝ Fibre :=
  branePlaneInFrame (mixedStageBoundaryBrane G φ stage side) (mixedStageCompatibleCoreSpatialEdgePoint G a u side s)
    (mixedStageCompatibleCoreSpatialEdgePoint_support G φ a u side s) (mixedStageCompatibleCoreSpatialEdgeFrame G a u T side s)

theorem mixedStageCompatibleCoreSpatialPlanes_mem (side : Bool) (s : ℝ) (v : Fibre) :
    v ∈ mixedStageCompatibleCoreSpatialPlanes G φ a u T side s ↔ (mixedStageBoundaryBrane G φ stage side).TangentAt
      (mixedStageCompatibleCoreSpatialEdgePoint G a u side s) (mixedStageCompatibleCoreSpatialEdgeFrame G a u T side s v) :=
  branePlaneInFrame_mem _ _ _ _ (mixedStageBoundaryBrane_valid G φ stage side).2.1.isEmbedding.injective v

theorem mixedStageCompatibleCoreSpatialPlanes_finrank (side : Bool) (s : ℝ) :
    finrank ℝ (mixedStageCompatibleCoreSpatialPlanes G φ a u T side s) =
      finrank ℝ (mixedStageBoundaryBrane G φ stage side).modelSpace := by
  let h := mixedStageBoundaryBrane_valid G φ stage side
  let : IsManifold (mixedStageBoundaryBrane G φ stage side).model ∞
      (mixedStageBoundaryBrane G φ stage side).carrier := h.1
  exact branePlaneInFrame_finrank _ _ _ _ h.2.1.isImmersion

/-- The literal spatial fibre takes these exact linear planes into the two
original curved supports, including a proper stage with both kinds of factors. -/
theorem mixedStageCompatibleCoreSpatialCompactTube_boundary (side : Bool) (s : ℝ) (v : Fibre)
    (hv : v ∈ mixedStageCompatibleCoreSpatialPlanes G φ a u T side s) :
    mixedStageCompatibleCoreSpatialCompactTube G φ a u T
        ((stripParameter s, if side then chordFinish else chordStart), v) ∈
      (mixedStageBoundaryBrane G φ stage side).support := by
  have hT := (mixedStageCompatibleCoreSpatialPlanes_mem G φ a u T side s v).1 hv
  cases side
  · let q : Square := (stripParameter s, chordStart)
    have hp := u.straightened_atLower a (stripParameter s)
    have hd : (B₀).TangentAt (U q) (T.tangentFromModel q v) := hT
    change mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v) ∈ (B₀).support
    rw [graphBranes_support, mixedStageCompatibleCoreSpatialCompactTube, mixedStageCompatibleCoreSpatialDirection_eq_native]
    exact mixedStageRawTube_lower G φ a (U q) (T.tangentFromModel q v) hp hd
  · let q : Square := (stripParameter s, chordFinish)
    have hd : (nativeStageBrane stage).TangentAt
        (TiltedTorus.productRotation R (U q))
        (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) (U q) (T.tangentFromModel q v)) := by
      have hE := (Diffeomorph.mfderivToContinuousLinearEquiv_coe (TiltedTorus.productRotation R)
        (by simp) (x := U q))
      exact DFunLike.congr_fun hE (T.tangentFromModel q v) ▸ hT
    have hR : graphAxisRotation (fun d ↦ ofLp (a d)) 1 = TiltedTorus.productRotation R := by
      simp only [graphAxisRotation, toLp_ofLp]
    change mixedStageCompatibleCoreSpatialCompactTube G φ a u T (q, v) ∈ (nativeStageBrane stage).support
    rw [nativeStageBrane_support, mixedStageCompatibleCoreSpatialCompactTube, mixedStageCompatibleCoreSpatialDirection_eq_native]
    exact mixedStageRawTube_upper G φ a stage (U q) (T.tangentFromModel q v) (by rwa [hR])

end JainFirst.Pairwise
