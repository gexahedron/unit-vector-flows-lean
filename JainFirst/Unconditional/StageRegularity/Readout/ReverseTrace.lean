module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import TauCeti.Topology.UniformlyLocallyConnected
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Reverse trace membership for the mixed-stage spatial recovery (package W)

Mixed-stage analogue of `RoundGraphSpatialReverseTrace.lean` (second model
`TrineSpatialReverseTrace.lean`), for an arbitrary compatible core
`m : MixedStageCompatibleCoreMap G stage` and a rotation transport `T` of its straightened map.

The stage-brane geometry used by the template's `graphBranes_embedded`:

* `mixedStageBoundaryBrane_support_uniformlyLocallyConnected`: both literal boundary supports
  (the vertex constraint below, the edge stage `edgeStage stage` above) are uniformly locally
  connected (compact supports of embedded boundaryless manifolds);
* `mixedStageCompatibleCoreMap_map_mem_boundaryBrane`: the boundary values of the core lie on the
  two supports.

Main theorem `exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius`: any recovery `Q`
satisfying the exact compact fibre formula reads every nearby point of the correct brane, at either
boundary edge, into the exact moving trace plane, with one ambient radius for both edges.
-/

@[expose] public noncomputable section

open Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000

/-! ## Stage-brane geometry -/

/-- Both literal boundary supports of a mixed stage are uniformly locally connected: each is the
compact image of a topological embedding of a manifold modelled on a boundaryless model. -/
theorem mixedStageBoundaryBrane_support_uniformlyLocallyConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (stage : Finset E) (side : Bool) :
    IsUniformlyLocallyConnected (mixedStageBoundaryBrane G φ stage side).support := by
  let B := mixedStageBoundaryBrane G φ stage side
  have hB := mixedStageBoundaryBrane_valid G φ stage side
  let : B.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
  let : LocallyConnectedSpace B.chartSpace := B.model.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace B.carrier := ChartedSpace.locallyConnectedSpace B.chartSpace B.carrier
  have he := hB.2.1.isEmbedding
  let : LocallyConnectedSpace B.support := he.toHomeomorph.symm.locallyConnectedSpace
  exact hB.2.2.isUniformlyLocallyConnected

/-- The two boundary values of a compatible core lie on the literal boundary supports: the vertex
constraint on the lower edge and the edge stage on the upper edge. -/
theorem mixedStageCompatibleCoreMap_map_mem_boundaryBrane
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (side : Bool) (r : ChordInterval) :
    m.map (r, if side then chordFinish else chordStart) ∈
      (mixedStageBoundaryBrane G φ stage side).support := by
  cases side
  · change m.map (r, chordStart) ∈ (graphBranes G φ Floer.V2.Label.vertex).support
    rw [graphBranes_support]
    exact m.atLower r
  · change m.map (r, chordFinish) ∈ (nativeStageBrane stage).support
    rw [nativeStageBrane_support]
    exact m.atUpper r

/-- The ambient inclusion of the sphere product preserves the product metric. -/
theorem mixedReadout_inclusion_dist {E : Type} [Fintype E] (x y : Dart E → UnitSphere) :
    dist (sphereProductInclusion (Dart E) x) (sphereProductInclusion (Dart E) y) = dist x y := by
  rw [dist_pi_def, dist_pi_def]
  rfl

/-! ## Reverse trace -/

/-- **Reverse trace.** Any recovery `Q` satisfying the exact compact fibre formula of the mixed
compact tube (continuous on `U ×ˢ ball 0 ρ`, vanishing at the centre features) reads every point of
the correct boundary brane that is ambient-close to the boundary value of the core into the exact
moving trace plane, with a single radius `ε ≤ ρ` on both entire boundary edges. -/
theorem exists_mixedStageCompatibleCoreSpatialRecovery_boundary_radius
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes m T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Set (RoundGraphSpatialFeature E)}
    (Q : RoundGraphSpatialFeature E × (Dart E → Vec3) → (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hRange : range (mixedStageCompatibleCoreSpatialFeatures G axes m T) ⊆ U)
    (hQ : ContinuousOn Q (U ×ˢ ball 0 ρ))
    (hCenter : ∀ q : ChordInterval × ChordInterval,
      Q (mixedStageCompatibleCoreSpatialFeatures G axes m T q, 0) = 0)
    (hRecover : ∀ (q : ChordInterval × ChordInterval) (y : Dart E → UnitSphere),
      ‖sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E) (m.map q)‖ < ρ →
      Q (mixedStageCompatibleCoreSpatialFeatures G axes m T q,
          sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E) (m.map q)) ∈
        ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius ∧
      mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
        (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes m T q,
          sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E) (m.map q))) = y) :
    ∃ ε > (0 : ℝ), ε ≤ ρ ∧
      ∀ (side : Bool) (s : ℝ) (y : Dart E → UnitSphere),
        y ∈ (mixedStageBoundaryBrane G φ stage side).support →
        let q : ChordInterval × ChordInterval :=
          (stripParameter s, if side then chordFinish else chordStart)
        ‖sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E) (m.map q)‖ < ε →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes m T q,
            sphereProductInclusion (Dart E) y - sphereProductInclusion (Dart E) (m.map q)) ∈
          mixedStageCompatibleCoreSpatialPlanes G φ axes m T side s := by
  let i := sphereProductInclusion (Dart E)
  let a := mixedStageCompatibleCoreSpatialFeatures G axes m T
  let Plane := mixedStageCompatibleCoreSpatialPlanes G φ axes m T
  let B (side : Bool) := mixedStageBoundaryBrane G φ stage side
  have hLoc (side : Bool) : IsUniformlyLocallyConnected (B side).support :=
    mixedStageBoundaryBrane_support_uniformlyLocallyConnected G φ stage side
  choose η hη hJoin using fun side : Bool ↦ (hLoc side).exists_isConnected (half_pos hρ)
  let ε := min ρ (min (η false) (η true))
  have hε : 0 < ε := lt_min hρ (lt_min (hη false) (hη true))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεη (side : Bool) : ε ≤ η side := (min_le_right _ _).trans (by cases side <;> simp)
  refine ⟨ε, hε, hερ, fun side s y hy ↦ ?_⟩
  dsimp only
  let q : ChordInterval × ChordInterval :=
    (stripParameter s, if side then chordFinish else chordStart)
  let p : Dart E → UnitSphere := m.map q
  let w : ℝ × ℝ := (s, if side then 1 else 0)
  let f (z : Dart E → EuclideanSpace ℝ (Fin 2)) := S.tube (w, z)
  let read (z : Dart E → UnitSphere) : Dart E → EuclideanSpace ℝ (Fin 2) := Q (a q, i z - i p)
  have hp : p ∈ (B side).support := mixedStageCompatibleCoreMap_map_mem_boundaryBrane φ m side (stripParameter s)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hq : (stripParameter w.1, chordParameter w.2) = q := by
    refine Prod.ext rfl ?_
    cases side
    · show chordParameter 0 = chordStart
      exact projIcc_of_mem _ chordStart.property
    · show chordParameter 1 = chordFinish
      exact projIcc_of_mem _ chordFinish.property
  have hPull (z : Dart E → EuclideanSpace ℝ (Fin 2)) :
      f z = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (q, z) := by
    change S.tube (w, z) = _
    rw [← S.compactTube_pullback, hTube, hq]
  intro hNear
  have hdist : dist p y < η side := by
    rw [dist_comm, ← mixedReadout_inclusion_dist, dist_eq_norm]
    exact hNear.trans_le (hεη side)
  obtain ⟨C, hCS, hC, hpC, hyC, hSmall⟩ := hJoin side p hp y hy hdist
  have hClose (z : Dart E → UnitSphere) (hz : z ∈ C) : ‖i z - i p‖ < ρ := by
    rw [← dist_eq_norm, mixedReadout_inclusion_dist]
    exact (hSmall z hz p hpC).trans_lt (half_lt_self hρ)
  have hRead : ContinuousOn read C := by
    apply hQ.comp (continuous_const.prodMk ((sphereProductInclusion_contMDiff (Dart E)).continuous.sub
      continuous_const)).continuousOn
    intro z hz
    exact ⟨hRange (mem_range_self q), mem_ball_zero_iff.mpr (hClose z hz)⟩
  have hBall : MapsTo read C (ball 0 S.radius) := fun z hz ↦ (hRecover q z (hClose z hz)).1
  have hRec (z : Dart E → UnitSphere) (hz : z ∈ C) : f (read z) = z :=
    (hPull (read z)).trans (hRecover q z (hClose z hz)).2
  have hInit : read p ∈ Plane side s := by
    change Q (a q, i p - i p) ∈ Plane side s
    rw [sub_self, hCenter]
    exact Submodule.zero_mem _
  have hFibre : ContDiff ℝ ∞ (fun z : Dart E → EuclideanSpace ℝ (Fin 2) ↦ (w, z)) :=
    contDiff_const.prodMk contDiff_id
  have hf : ContMDiffOn 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (sphereProductModel (Dart E)) ∞ f
      (ball 0 S.radius) :=
    S.tube_smooth.comp hFibre.contMDiff.contMDiffOn fun _ hz ↦ ⟨hw, hz⟩
  have hSupport (z : Dart E → EuclideanSpace ℝ (Fin 2))
      (hz : z ∈ (Plane side s : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ∩ ball 0 S.radius) :
      f z ∈ (B side).support := by
    rw [hPull]
    exact mixedStageCompatibleCoreSpatialCompactTube_boundary G φ axes m T side s z hz.1
  let B₀ := B side
  have hB := mixedStageBoundaryBrane_valid G φ stage side
  let : B₀.model.Boundaryless := mixedStageBoundaryBrane_boundaryless G φ stage side
  let : IsManifold B₀.model ∞ B₀.carrier := hB.1
  let : FiniteDimensional ℝ B₀.modelSpace := B₀.finiteDimension
  have hLocal (z : Dart E → EuclideanSpace ℝ (Fin 2))
      (hz : z ∈ (Plane side s : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ∩ ball 0 S.radius) :
      f '' ((Plane side s : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ∩ ball 0 S.radius) ∈
        𝓝[B₀.support] (f z) := by
    apply spatialFiberBoundary_image_mem_nhdsWithin B₀ hB.2.1.isSmoothEmbedding f (Plane side s)
      S.radius hf hSupport (mixedStageCompatibleCoreSpatialPlanes_finrank G φ axes m T side s) hz.1 hz.2
    intro v v' hv
    apply (S.tube_frame w z hz.2).symm.injective
    rw [S.tube_frame_symm w z hz.2 v, S.tube_frame_symm w z hz.2 v']
    exact hv
  exact spatialFiberBoundary_recovery_mem_of_isConnected (Plane side s) S.radius f read hC hCS
    hpC hyC hRead hBall hRec hInit (S.tube_injective w) hLocal

end JainFirst.Unconditional.StageRegularity
