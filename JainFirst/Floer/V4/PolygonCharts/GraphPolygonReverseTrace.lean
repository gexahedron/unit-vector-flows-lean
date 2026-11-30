module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeRecovery
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceBoundary
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryOpen
public import JainFirst.Floer.V4.PairExistence.SpatialFiberBoundaryRecovery
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import TauCeti.Topology.UniformlyLocallyConnected
import JainFirst.Floer.V4.Cards.NodesDomains
import JainFirst.GraphNativeStripConcentration

/-! On a common ambient neighborhood, the actual inverse displacement of
each labelled brane point belongs to the corresponding native trace plane. -/

public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4.GraphPolygonReferenceField

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : PolygonDomain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n + 1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Features" => ((Fin (n + 1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "incl" => sphereProductInclusion D
local notation "B" i:max => NativeInterface.V2.graphBranes G φ (Floer.V2.decoration (labels i))
local notation "Plane" => A.planes G φ labels hSide

private theorem graphPolygonBrane_support_uniformlyLocallyConnected (i : Fin (n + 1)) :
    IsUniformlyLocallyConnected (B i).support := by
  let b := B i
  let : b.model.Boundaryless := graphBrane_model_boundaryless G φ _
  let : LocallyConnectedSpace b.chartSpace := b.model.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace b.carrier := ChartedSpace.locallyConnectedSpace b.chartSpace b.carrier
  have he := (graphBranes_embedded G φ (Floer.V2.decoration (labels i))).2.1
  let : LocallyConnectedSpace b.support := he.toHomeomorph.symm.locallyConnectedSpace
  exact (graphBranes_embedded G φ (Floer.V2.decoration (labels i))).2.2.isUniformlyLocallyConnected

private theorem graphPolygonBrane_model_finiteDimensional (i : Fin (n + 1)) :
    FiniteDimensional ℝ (B i).modelSpace := by
  generalize Floer.V2.decoration (labels i) = a
  cases a <;> dsimp [NativeInterface.V2.graphBranes] <;> infer_instance

omit [Fintype V] in
private theorem graphPolygonInclusion_dist (p y : P) : dist (incl p) (incl y) = dist p y :=
  (sphereProductInclusion_isometry D).dist_eq p y

/-- The same uniform inverse takes nearby points in each actual graph brane into
its original moving plane, with one ambient radius for all labelled sides. -/
theorem exists_tube_recovery_boundary_radius {r ρ : ℝ} (hρ : 0 < ρ)
    (hInj : ∀ w, InjOn (fun v ↦ A.tube G φ labels (w, v)) (ball (0 : Fibre) r))
    (hVert : ∀ w v, v ∈ ball (0 : Fibre) r → Injective
      (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ A.tube G φ labels (w, a)) v))
    {U : Set Features} (Q : Features × Raw → Fibre)
    (hRange : range A.features ⊆ U) (hQ : ContinuousOn Q (U ×ˢ ball (0 : Raw) ρ))
    (hZero : ∀ w, Q (A.features w, 0) = 0)
    (hRecover : ∀ w ∈ d.surface, ∀ y : P, ‖incl y - incl (u w)‖ < ρ →
      let v := Q (A.features w, incl y - incl (u w))
      v ∈ ball (0 : Fibre) r ∧ A.tube G φ labels (w, v) = y) :
    ∃ ε > (0 : ℝ), ε ≤ ρ ∧
      ∀ (i : Fin (n + 1)) (w : ℂ), w ∈ d.side i → ∀ y ∈ (B i).support,
        ‖incl y - incl (u w)‖ < ε → Q (A.features w, incl y - incl (u w)) ∈ Plane i w := by
  choose η hη hJoin using fun i : Fin (n + 1) ↦
    (graphPolygonBrane_support_uniformlyLocallyConnected G φ labels i).exists_isConnected (half_pos hρ)
  let η₀ := Finset.univ.inf' Finset.univ_nonempty η
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hη i
  let ε := min ρ η₀
  have hεη (i : Fin (n + 1)) : ε ≤ η i :=
    (min_le_right _ _).trans (Finset.inf'_le η (Finset.mem_univ i))
  refine ⟨ε, lt_min hρ hη₀, min_le_left _ _, ?_⟩
  intro i w hw y hy hNear
  let p := u w
  let f (v : Fibre) := A.tube G φ labels (w, v)
  let read (z : P) := Q (A.features w, incl z - incl p)
  have hp : p ∈ (B i).support := by
    rw [graphBranes_support]
    exact hSide i hw
  have hwS : w ∈ d.surface := d.side_subset_surface i hw
  have hdist : dist p y < η i := by
    rw [dist_comm, ← graphPolygonInclusion_dist (E := E), dist_eq_norm]
    exact hNear.trans_le (hεη i)
  obtain ⟨C, hCS, hC, hpC, hyC, hSmall⟩ := hJoin i p hp y hy hdist
  have hClose (z : P) (hz : z ∈ C) : ‖incl z - incl p‖ < ρ := by
    rw [← dist_eq_norm, graphPolygonInclusion_dist (E := E)]
    exact (hSmall z hz p hpC).trans_lt (half_lt_self hρ)
  have hRead : ContinuousOn read C := by
    apply hQ.comp (continuous_const.prodMk ((sphereProductInclusion_contMDiff D).continuous.sub
      continuous_const)).continuousOn
    exact fun z hz ↦ ⟨hRange (mem_range_self w), mem_ball_zero_iff.mpr (hClose z hz)⟩
  have hBall : MapsTo read C (ball 0 r) := fun z hz ↦ (hRecover w hwS z (hClose z hz)).1
  have hRec (z : P) (hz : z ∈ C) : f (read z) = z := (hRecover w hwS z (hClose z hz)).2
  have hInit : read p ∈ Plane i w := by
    change Q (A.features w, incl p - incl p) ∈ Plane i w
    rw [sub_self, hZero]
    exact Submodule.zero_mem _
  let b := B i
  have hB := graphBranes_valid G φ (Floer.V2.decoration (labels i))
  let : b.model.Boundaryless := graphBrane_model_boundaryless G φ _
  let : IsManifold b.model ∞ b.carrier := hB.1
  let : FiniteDimensional ℝ b.modelSpace := graphPolygonBrane_model_finiteDimensional G φ labels i
  have hSupport (z : Fibre) (hz : z ∈ (Plane i w : Set Fibre) ∩ ball 0 r) :
      f z ∈ b.support := A.tube_mem_side G φ labels hSide hw hz.1
  have hLocal (z : Fibre) (hz : z ∈ (Plane i w : Set Fibre) ∩ ball 0 r) :
      f '' ((Plane i w : Set Fibre) ∩ ball 0 r) ∈ 𝓝[b.support] (f z) :=
    spatialFiberBoundary_image_mem_nhdsWithin b hB.2.1.isSmoothEmbedding f (Plane i w) r
      (A.contMDiff_tube_fibre G φ labels w).contMDiffOn hSupport
      (A.planes_finrank G φ labels hSide hw) hz.1 hz.2 (hVert w z hz.2)
  exact spatialFiberBoundary_recovery_mem_of_isConnected (Plane i w) r f read hC hCS
    hpC hyC hRead hBall hRec hInit (hInj w) hLocal

end JainFirst.Floer.V4.GraphPolygonReferenceField
