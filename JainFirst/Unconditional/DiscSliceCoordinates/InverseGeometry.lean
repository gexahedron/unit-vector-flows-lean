module

public import JainFirst.Unconditional.DiscFaceBoundaryTraces.SpatialBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
import all JainFirst.NativeInterface.V2.Data

/-!
# Uniform ambient coordinates in the original spatial tube

The compact plane-image argument also applies to the whole ambient
manifold, with its identity presentation and the full model plane.
Consequently one radius works before the particular tube is supplied.
The continuous inverse below is recovered from the original fibre
inequality, so neither the tube nor its original radius is reselected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 DiscFaceBoundaryTraces

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

include I in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Compactness and the actual boundaryless atlas give a uniform
connected-neighbourhood modulus for the whole ambient target. -/
theorem ambient_uniformlyLocallyConnected [CompactSpace M] :
    IsUniformlyLocallyConnected (univ : Set M) := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let : LocallyConnectedSpace (univ : Set M) := (Homeomorph.Set.univ M).locallyConnectedSpace
  exact (isCompact_univ : IsCompact (univ : Set M)).isUniformlyLocallyConnected

/-- A common physical neighbourhood lies in every actual fibre image.
The inverse value is in the smaller ball, while uniqueness continues
to hold in the tube's full original ball. -/
theorem exists_uniform_spatial_inverse_radius
    (hLoc : IsUniformlyLocallyConnected (univ : Set M))
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    ∃ η > (0 : ℝ), ∀ (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
      (T : SpatialStripTube I (M := M) δ planes) (z : Point),
      z ∈ closedStrip → R ≤ T.radius →
      (∀ v ∈ ball (0 : E) R,
        dist (T.tube (z,v)) (T.tube (z,0)) ≤ L * ‖v‖ ∧
        ‖v‖ ≤ L * dist (T.tube (z,v)) (T.tube (z,0))) →
      ∀ y : M, dist y (T.tube (z,0)) < η →
        ∃ v ∈ ball (0 : E) (R/2), T.tube (z,v) = y ∧
          ‖v‖ ≤ L * dist y (T.tube (z,0)) ∧
          ∀ v' ∈ ball (0 : E) T.radius, T.tube (z,v') = y → v' = v := by
  let B : BraneData I M :=
    { modelSpace := E
      chartSpace := H
      model := I
      carrier := M
      embedding := id }
  have hB : IsSmoothEmbedding B.model I ∞ B.embedding := IsSmoothEmbedding.id
  have hSupport : B.support = univ := by
    simp only [BraneData.support, B, range_id]
  have hLocB : IsUniformlyLocallyConnected B.support := hSupport.symm ▸ hLoc
  obtain ⟨η,hη,r,hr,hrR,hUse⟩ :=
    exists_uniform_spatial_boundary_radii B hB hLocB hR hL
  refine ⟨η,hη,fun δ planes T z hz hRT hBound y hy ↦ ?_⟩
  have hDim : finrank ℝ (⊤ : Submodule ℝ E) = finrank ℝ B.modelSpace := by
    simp only [finrank_top, B]
  have hForward (v : E) (_hv : v ∈ (⊤ : Submodule ℝ E))
      (_hvr : v ∈ ball (0 : E) R) : T.tube (z,v) ∈ B.support := by
    rw [hSupport]
    exact mem_univ _
  obtain ⟨hCover,_⟩ := hUse δ planes T z hz hRT ⊤ hDim hForward hBound
  have hyB : y ∈ B.support := hSupport.symm ▸ mem_univ y
  obtain ⟨v,hv,hvEq⟩ := hCover y hyB hy
  have hvR : v ∈ ball (0 : E) R := ball_subset_ball (half_le_self hR.le) hv.2
  have hvT : v ∈ ball (0 : E) T.radius := ball_subset_ball hRT hvR
  refine ⟨v,hv.2,hvEq,?_,?_⟩
  · simpa only [hvEq] using (hBound v hvR).2
  · intro v' hv' hvEq'
    exact (T.tube_injective z) hv' hvT (hvEq'.trans hvEq.symm)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The genuine fibre inverse inequality gives continuity of any
already recovered coordinate field, including at the physical strip
boundary. No first derivative or Sobolev bound is assumed here. -/
theorem continuousOn_spatial_inverse_field
    {δ R L : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (hRT : R ≤ T.radius)
    (q : C(Square,M)) (ξ : Point → E)
    (hξ : ∀ z ∈ closedStrip, ξ z ∈ ball (0 : E) R)
    (hRead : ∀ z ∈ closedStrip, T.tube (z,ξ z) = stripMap q z)
    (hLip : ∀ z ∈ closedStrip, ∀ v ∈ ball (0 : E) R,
      ∀ w ∈ ball (0 : E) R,
      ‖w-v‖ ≤ L * dist (T.tube (z,w)) (T.tube (z,v))) :
    ContinuousOn ξ closedStrip := by
  intro z hz
  have hFixed : ContinuousWithinAt (fun z' : Point ↦ T.tube (z',ξ z)) closedStrip z := by
    have hFixedOn : ContinuousOn (fun z' : Point ↦ T.tube (z',ξ z)) closedStrip :=
      T.tube_smooth.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun z' hz' ↦ ⟨hz',ball_subset_ball hRT (hξ z hz)⟩)
    exact hFixedOn z hz
  have hPhysical : ContinuousWithinAt (stripMap q) closedStrip z :=
    (q.continuous.comp
      ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))).continuousWithinAt
  have hLimit : Tendsto (fun z' : Point ↦ L * dist (stripMap q z') (T.tube (z',ξ z)))
      (𝓝[closedStrip] z) (𝓝 0) := by
    have h := (hPhysical.dist hFixed).const_mul L
    simpa only [hRead z hz,dist_self,mul_zero] using h
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hLimit
  filter_upwards [self_mem_nhdsWithin] with z' hz'
  simpa only [hRead z' hz'] using hLip z' hz' (ξ z) (hξ z hz) (ξ z') (hξ z' hz')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Pointwise physical inverse existence supplies one global field in
the actual tube. It is continuous and has a value bound in terms of
the original compactified-map distance. -/
theorem exists_continuous_spatial_inverse_field
    {δ R L η : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes)
    (hR : 0 < R) (hRT : R ≤ T.radius) (hL : 0 ≤ L)
    (hCover : ∀ z ∈ closedStrip, ∀ y : M, dist y (T.tube (z,0)) < η →
      ∃ v ∈ ball (0 : E) (R/2), T.tube (z,v) = y)
    (hLip : ∀ z ∈ closedStrip, ∀ v ∈ ball (0 : E) R,
      ∀ w ∈ ball (0 : E) R,
      ‖w-v‖ ≤ L * dist (T.tube (z,w)) (T.tube (z,v)))
    (q : C(Square,M)) (hNear : dist q (T.map 0) < η) :
    ∃ ξ : Point → E, ContinuousOn ξ closedStrip ∧
      ∀ z ∈ closedStrip, ξ z ∈ ball (0 : E) (R/2) ∧
        T.tube (z,ξ z) = stripMap q z ∧ ‖ξ z‖ ≤ L * dist q (T.map 0) := by
  classical
  have hDist (z : Point) : dist (stripMap q z) (T.tube (z,0)) ≤ dist q (T.map 0) := by
    have h := (ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist q (T.map 0)))
      (stripParameter z.1,chordParameter z.2)
    simpa only [stripMap,T.map_zero,T.compactTube_pullback] using h
  have hExist (z : Point) (hz : z ∈ closedStrip) :
      ∃ v ∈ ball (0 : E) (R/2), T.tube (z,v) = stripMap q z :=
    hCover z hz (stripMap q z) ((hDist z).trans_lt hNear)
  let ξ (z : Point) : E := if hz : z ∈ closedStrip then (hExist z hz).choose else 0
  have hξ (z : Point) (hz : z ∈ closedStrip) :
      ξ z ∈ ball (0 : E) (R/2) ∧ T.tube (z,ξ z) = stripMap q z := by
    simpa only [ξ,dite_eq_left hz] using (hExist z hz).choose_spec
  have hSmall (z : Point) (hz : z ∈ closedStrip) : ξ z ∈ ball (0 : E) R :=
    ball_subset_ball (half_le_self hR.le) (hξ z hz).1
  refine ⟨ξ,continuousOn_spatial_inverse_field T hRT q ξ hSmall
    (fun z hz ↦ (hξ z hz).2) hLip,fun z hz ↦ ⟨(hξ z hz).1,(hξ z hz).2,?_⟩⟩
  have h := hLip z hz 0 (mem_ball_self hR) (ξ z) (hSmall z hz)
  rw [sub_zero,(hξ z hz).2] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hDist z) hL)

end JainFirst.Unconditional.DiscSliceCoordinates
