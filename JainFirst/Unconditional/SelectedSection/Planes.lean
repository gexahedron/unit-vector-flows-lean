module

public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundary
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube
import all JainFirst.NativeInterface.V2.Application
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The moving trace planes are the tangent planes of the original branes (part C)

`spatialStripTube_boundaryPlanes`: for **every** spatial strip tube `S` at a weight `δ ≥ 0` on the
moving trace planes of a compatible core `m` and a frame `T` whose compact tube is the canonical
one, along both boundary lines of every state `b` of the tube region the tube frame takes the planes
exactly to the tangent spaces of the vertex brane (lower side) and of the stage brane (upper side)
at the actual boundary point `stripMap (S.map b) (s, side)`. This is the shape `hPlanes` proved for
the particular tube of `exists_mixedStageCompatibleCore_spatialStripTube`
(MixedStageCompatibleCoreSpatialStripTube.lean:64); here it is proved for any tube with the
canonical compact tube, so it applies to the retained tube `Tᵤ`.

Inputs: `value_mem_movingPlane_of_region` (SpatialStripCompletedTrace.lean:33: completed boundary
values lie in the planes), `mixedStageCompatibleCoreSpatialCompactTube_boundary`
(MixedStageCompatibleCoreSpatialPlanes.lean:109: the canonical tube maps the planes into the brane
supports), `spatialFiberBoundary_tangentAt` (SpatialFiberBoundary.lean:35), and the tube axioms
`tube_frame_symm`, `frame_eq_tubeFrame`, `stripMap_eq_tube`.

`planes_mem_iff` restates the definition of the planes: brane tangent planes at the boundary
points of the straightened core, read in the frame (`mixedStageCompatibleCoreSpatialPlanes_mem`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every tube on the moving trace planes with the canonical compact tube reads the original brane
tangents along both boundary lines of every state of its region. -/
theorem spatialStripTube_boundaryPlanes (axes : D → Vec3) {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (m.straightened axes))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T) :
    ∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
      (v : TangentSpace Iₛ (stripMap (S.map b) (s, if side then 1 else 0))),
      S.frame b (s, if side then 1 else 0) v ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s ↔
        (mixedStageBoundaryBrane G φ stage side).TangentAt
          (stripMap (S.map b) (s, if side then 1 else 0)) v := by
  intro b hb side s v
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  let a : Fibre := S.value b ⟨w, hw⟩
  have hBall : a ∈ ball (0 : Fibre) S.radius := S.value_ball hb ⟨w, hw⟩
  have ha : a ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s :=
    S.value_mem_movingPlane_of_region hδ hb side s hw
  let f : Fibre → Pt := fun y ↦ S.tube (w, y)
  have hf : ContMDiffOn 𝓘(ℝ, Fibre) Iₛ ∞ f (ball 0 S.radius) :=
    S.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
      (fun _ hy ↦ ⟨hw, hy⟩)
  let Z := mixedStageBoundaryBrane G φ stage side
  have hZ := mixedStageBoundaryBrane_valid G φ stage side
  let : IsManifold Z.model ∞ Z.carrier := hZ.1
  let : Z.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
  have hq : ((stripParameter w.1, chordParameter w.2) : Square) =
      (stripParameter s, if side then chordFinish else chordStart) := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    cases side
    · exact congrArg Subtype.val
        (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val
        (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have himage : ∀ y ∈ (mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s : Set Fibre) ∩
      ball 0 S.radius, f y ∈ Z.support := by
    intro y hy
    change S.tube (w, y) ∈ Z.support
    rw [← S.compactTube_pullback, hTube, hq]
    exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes m T side s y hy.1
  let e : Fibre ≃L[ℝ] TangentSpace Iₛ (f a) := (S.tube_frame w a hBall).symm
  have he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ f a :=
    ContinuousLinearMap.ext fun x ↦ S.tube_frame_symm w a hBall x
  have hFibre := spatialFiberBoundary_tangentAt Z hZ.2.1.isSmoothEmbedding f
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s) S.radius hf himage
    (mixedStageCompatibleCoreSpatialPlanes_finrank G φ axes m T side s) ha hBall e he
    (show Fibre from v)
  have hFrame : (S.frame b w : Fibre ≃L[ℝ] Fibre) = S.tube_frame w a hBall :=
    S.frame_eq_tubeFrame hb hw
  have hVal : stripMap (S.map b) w = f a := S.stripMap_eq_tube hb hw
  exact (congrArg (fun C : Fibre ≃L[ℝ] Fibre ↦
      C (show Fibre from v) ∈ mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s)
      hFrame).to_iff.trans (hFibre.trans
        (congrArg (fun x : Pt ↦ Z.TangentAt x (show Fibre from v)) hVal.symm).to_iff)

namespace CompletedPhysicalSection

variable {G φ}

/-- Part C for the retained tube: the planes of the chart are the tangent planes of the original
vertex brane and stage brane along the boundary of every state of the tube region. -/
theorem boundaryPlanes {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : C.BoundaryPlanes := by
  have hδ : 0 < δ := C.realized.2.2.2.1
  exact spatialStripTube_boundaryPlanes G φ axes (core u) C.frame hδ.le C.tube C.compactTube_eq

/-- Part C at the centre: at the boundary points of the original strip `u` the retained frame
takes the planes to the tangent spaces of the vertex brane (`side = false`) and of the stage brane
(`side = true`). -/
theorem centre_boundaryPlanes {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (side : Bool) (s : ℝ) (v : Fibre) :
    C.tube.frame 0 (s, if side then 1 else 0) v ∈ C.planes side s ↔
      (mixedStageBoundaryBrane G φ stage side).TangentAt
        (stripMap u.map (s, if side then 1 else 0)) v :=
  (C.boundaryPlanes 0 C.tube.zero_mem_region side s v).trans
    (congrArg (fun x : C(ChordInterval × ChordInterval, Pt) ↦
      (mixedStageBoundaryBrane G φ stage side).TangentAt
        (stripMap x (s, if side then 1 else 0)) (show Fibre from v)) C.map_zero).to_iff

/-- The retained planes are, by definition, the tangent planes of the original branes at the
boundary points of the straightened core, read in the retained frame. -/
theorem planes_mem_iff {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (side : Bool) (s : ℝ) (v : Fibre) :
    v ∈ C.planes side s ↔ (mixedStageBoundaryBrane G φ stage side).TangentAt
      (mixedStageCompatibleCoreSpatialEdgePoint G axes (core u) side s)
      (mixedStageCompatibleCoreSpatialEdgeFrame G axes (core u) C.frame side s v) :=
  mixedStageCompatibleCoreSpatialPlanes_mem G φ axes (core u) C.frame side s v

end CompletedPhysicalSection

end JainFirst.Unconditional.SelectedSection
