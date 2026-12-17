module

public import JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTube
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Data

/-!
# Actual boundary planes of the moving selected graph tube

Pull the native brane tangent back by the chosen rotation frame at each
edge. At the top, its frame includes the exact time-one rotation. The
nonlinear fibre map preserves each of these pulled-back planes.
-/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

section FramePlane

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Read the literal embedded brane tangent in a specified model frame. -/
def branePlaneInFrame (B : BraneData I M) (x : M) (hx : x ∈ B.support)
    (e : F ≃L[ℝ] TangentSpace I x) : Submodule ℝ F :=
  ((B.tangent hx.choose).map (tangentSpaceCast I (B.embedding hx.choose) x).toLinearMap).comap
    e.toLinearMap

omit [IsManifold I ∞ M] in
theorem branePlaneInFrame_mem (B : BraneData I M) (x : M) (hx : x ∈ B.support)
    (e : F ≃L[ℝ] TangentSpace I x) (hB : Injective B.embedding) (w : F) :
    w ∈ branePlaneInFrame B x hx e ↔ B.TangentAt x (e w) := by
  rw [tangentAt_iff_mem_tangent B hB hx.choose hx.choose_spec]
  change e w ∈ (B.tangent hx.choose).map (LinearMap.id : F →ₗ[ℝ] F) ↔
    e w ∈ B.tangent hx.choose
  rw [Submodule.map_id]

omit [IsManifold I ∞ M] in
theorem branePlaneInFrame_finrank (B : BraneData I M) [IsManifold B.model ∞ B.carrier]
    (x : M) (hx : x ∈ B.support) (e : F ≃L[ℝ] TangentSpace I x)
    (hB : IsImmersion B.model I ∞ B.embedding) :
    finrank ℝ (branePlaneInFrame B x hx e) = finrank ℝ B.modelSpace := by
  unfold branePlaneInFrame
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  exact (LinearEquiv.ofInjective (mfderiv B.model I B.embedding hx.choose).toLinearMap
    (hB.mfderiv_injective (by simp) hx.choose)).finrank_eq.symm

end FramePlane

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "R" => graphHeightUpperRotation G φ X Y
local notation "B" A => NativeInterface.V2.graphBranes G φ (V2.decoration A)
local notation "L" A => V2.decoratedLabels G A

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

/-- The physical brane point before taking its pulled-back tangent. -/
def roundGraphSpatialEdgePoint (side : Bool) (s : ℝ) : P :=
  if side then TiltedTorus.productRotation R (U (stripParameter s, chordFinish))
  else U (stripParameter s, chordStart)

theorem roundGraphSpatialEdgePoint_support (side : Bool) (s : ℝ) :
    roundGraphSpatialEdgePoint G φ u side s ∈ (B (if side then Y else X)).support := by
  rw [graphBranes_support]
  cases side
  · exact heightGraphStripStraightenedMap_lower G X Y φ u (stripParameter s)
  · have h := heightGraphStripStraightenedMap_upper G X Y φ u (stripParameter s)
    rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y] at h
    exact h

/-- At the upper edge the brane tangent is read after applying the actual
time-one differential to the untwisted tangent. -/
def roundGraphSpatialEdgeFrame (side : Bool) (s : ℝ) :
    Fibre ≃L[ℝ] TangentSpace Iₛ (roundGraphSpatialEdgePoint G φ u side s) := by
  cases side
  · exact T.tangentFromModel (stripParameter s, chordStart)
  · exact (T.tangentFromModel (stripParameter s, chordFinish)).trans
      ((TiltedTorus.productRotation R).mfderivToContinuousLinearEquiv (by simp)
        (U (stripParameter s, chordFinish)))

/-- The curved graph boundary condition on the actual native completion. -/
def roundGraphSpatialPlanes (side : Bool) (s : ℝ) : Submodule ℝ Fibre :=
  branePlaneInFrame (B (if side then Y else X)) (roundGraphSpatialEdgePoint G φ u side s)
    (roundGraphSpatialEdgePoint_support G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s)

theorem roundGraphSpatialPlanes_mem (side : Bool) (s : ℝ) (v : Fibre) :
    v ∈ roundGraphSpatialPlanes G φ u T side s ↔ (B (if side then Y else X)).TangentAt
      (roundGraphSpatialEdgePoint G φ u side s) (roundGraphSpatialEdgeFrame G φ u T side s v) := by
  let h := graphBranes_valid G φ (V2.decoration (if side then Y else X))
  exact branePlaneInFrame_mem _ _ _ _ h.2.1.isEmbedding.injective v

theorem roundGraphSpatialPlanes_finrank (side : Bool) (s : ℝ) :
    finrank ℝ (roundGraphSpatialPlanes G φ u T side s) =
      finrank ℝ (B (if side then Y else X)).modelSpace := by
  let h := graphBranes_valid G φ (V2.decoration (if side then Y else X))
  let : IsManifold (B (if side then Y else X)).model ∞ (B (if side then Y else X)).carrier := h.1
  exact branePlaneInFrame_finrank _ _ _ _ h.2.1.isImmersion

private theorem graphAxisRotation_zero_time (a : D → Fin 3 → ℝ) (x : P) :
    graphAxisRotation a 0 x = x := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [graphAxisRotation_coordinates, zero_smul, NormedSpace.exp_zero, one_mulVec]

/-- The actual formula takes each curved plane into its exact graph support. -/
theorem roundGraphSpatialCompactTube_boundary (side : Bool) (s : ℝ) (v : Fibre)
    (hv : v ∈ roundGraphSpatialPlanes G φ u T side s) :
    roundGraphSpatialCompactTube G φ u T
        ((stripParameter s, if side then chordFinish else chordStart), v) ∈
      (B (if side then Y else X)).support := by
  have hT := (roundGraphSpatialPlanes_mem G φ u T side s v).1 hv
  rw [graphBranes_support]
  cases side
  · let q : Square := (stripParameter s, chordStart)
    have hP := heightGraphStripStraightenedMap_lower G X Y φ u (stripParameter s)
    have he := graphBlendedRotationAxis_lower G φ X Y (U q) (T.tangentFromModel q v) hP hT
    change roundGraphSpatialCompactTube G φ u T (q, v) ∈ L X
    rw [roundGraphSpatialCompactTube, roundGraphSpatialDirection_eq_native,
      roundGraphRawTube]
    change graphAxisRotation _ 0 (graphAxisRotation _ 1 (U q)) ∈ L X
    rw [graphAxisRotation_zero_time]
    exact he
  · let q : Square := (stripParameter s, chordFinish)
    have hp := heightGraphStripStraightenedMap_upper G X Y φ u (stripParameter s)
    rw [roundGraphHeight_timeOne_eq_productRotation G φ X Y] at hp
    have hd : (B Y).TangentAt
        (TiltedTorus.productRotation R (U q))
        (mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) (U q) (T.tangentFromModel q v)) := by
      have hE := (Diffeomorph.mfderivToContinuousLinearEquiv_coe (TiltedTorus.productRotation R)
        (by simp) (x := U q))
      have he := DFunLike.congr_fun hE (T.tangentFromModel q v)
      exact he ▸ hT
    have he := graphBlendedRotationAxis_upper G φ X Y (U q) (T.tangentFromModel q v) hp hd
    change roundGraphSpatialCompactTube G φ u T (q, v) ∈ L Y
    rw [roundGraphSpatialCompactTube, roundGraphSpatialDirection_eq_native, roundGraphRawTube]
    change graphAxisRotation (fun d ↦ ofLp (roundGraphHeightAxes G φ X Y d)) 1
      (graphAxisRotation _ 1 (U q)) ∈ L Y
    rw [← roundGraphHeight_chordFlow_eq_axisRotation G φ X Y 1,
      roundGraphHeight_timeOne_eq_productRotation G φ X Y]
    exact he

end JainFirst.Floer.V4
