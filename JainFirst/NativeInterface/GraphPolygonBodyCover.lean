module

public import JainFirst.NativeInterface.GraphPolygonBodyFrames
public import JainFirst.NativeInterface.PolygonBodyFrameWindows
public import JainFirst.Analysis.FiniteCompactPartitionGuards
public import JainFirst.DiscBoundaryExpansionPartition

/-! A finite cover of the actual compact polygon body by genuine local
transverse frames, with smooth scalar partitions and insertion guards. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ω₀" => GraphPolygonReferenceField.modelSymplecticForm u

/-- A physical open set is supported in an actual interior or labelled
boundary frame, with its original conformal chart and inverse. -/
def GraphBodyFrameWindow (C : ℂ → AlmostComplexStructure Fibre) (U : Set ℂ) : Prop :=
  (∃ (P : InteriorPatch)
      (F : StripTransverseLocalFrame (fun _ _ ↦ (⊤ : Submodule ℝ Fibre))
        (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) 0),
    F.region ⊆ P.model ∧ closure U ⊆ (P.physical : Set ℂ) ∧
      MapsTo P.chart.symm (closure U) F.region) ∨
  (∃ (i : Fin (n+1)) (P : BoundaryPatch d i)
      (F : StripTransverseLocalFrame (P.graphPlanes G φ labels A hSide)
        (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) 0),
    F.region ⊆ P.modelWindow ∧ closure U ⊆ P.physicalWindow ∧
      MapsTo P.inverse (closure U) F.region)

include G φ labels A hSide in
/-- The original graph geometry supplies a comparison plane; it is not
an additional analytic hypothesis. -/
theorem exists_graph_modelLagrangian : ∃ L : Submodule ℝ Fibre, (Ω₀).IsLagrangian L := by
  let t := (d.angle (Fin.last n) - 2 * Real.pi + d.angle 0) / 2
  have hGap : d.angle (Fin.last n) - 2 * Real.pi < d.angle 0 := by
    linarith [d.angle_lt (Fin.last n),d.angle_nonneg 0]
  have hz : Complex.exp ((t : ℂ) * Complex.I) ∈ d.side 0 := by
    refine ⟨t,?_,rfl⟩
    change d.angle (Fin.last n) - 2 * Real.pi < t ∧ t < d.angle 0
    dsimp [t]
    constructor <;> linarith
  exact ⟨A.planes G φ labels hSide 0 _,A.planes_isLagrangian G φ labels hSide hz⟩

/-- Every point of the actual punctured surface lies in a body-frame
window, including all regular boundary points. -/
theorem exists_graphBodyFrameWindow (hn : 1 ≤ n)
    (C : ℂ → AlmostComplexStructure Fibre)
    (hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface)
    (hComp : ∀ z ∈ d.surface, (Ω₀).Compatible (C z)) {z : ℂ} (hz : z ∈ d.surface) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ IsCompact (closure U) ∧
      GraphBodyFrameWindow G φ labels A hSide C U := by
  by_cases hzi : z ∈ openDisc
  · obtain ⟨P,hP⟩ := InteriorPatch.exists_center hzi
    obtain ⟨L,hL⟩ := exists_graph_modelLagrangian G φ labels A hSide
    obtain ⟨F,hFx,hFr⟩ := P.exists_compatible_coreFrame (Ω₀) L hL C hC hComp
    have hzP : z ∈ P.physical := hP ▸ P.center_mem_physical
    have hInv : P.chart.symm z = (0,1/2) := by simp [P.chart_symm_apply,hP]
    obtain ⟨U,hU,hzU,hK,hUP,hUW⟩ := P.exists_physical_frameWindow F.regionOpen hzP
      (show P.chart.symm z ∈ F.region from hInv.symm ▸ hFx)
    exact ⟨U,hU,hzU,hK,Or.inl ⟨P,F,hFr,hUP,hUW⟩⟩
  · have hzBoundary : z ∈ discBoundary :=
      mem_sphere.2 (le_antisymm (mem_closedBall.1 hz.1) (le_of_not_gt (mt mem_ball.2 hzi)))
    have hzSides : z ∈ ⋃ i, d.side i := by
      rw [DiscBoundaryExpansion.originalSides_partition]
      exact ⟨hz,hzBoundary⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 hzSides
    obtain ⟨P,hP⟩ := BoundaryPatch.exists_at hn hi
    obtain ⟨F,hFx,hFr⟩ := P.exists_graph_coreFrame G φ labels A hSide C hC hComp
    have hCoord : P.halfPlaneCoord (0,0) = (P.anchor : ℂ) := by
      change Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) + (P.anchor : ℂ) = _
      rw [map_zero,zero_add]
    have hChart : P.chart (0,0) = z := by
      change V2.MarkedAffineSplice.fromOutputHalfPlane d (P.halfPlaneCoord (0,0)) = z
      rw [hCoord]
      exact hP
    have hInv : P.inverse z = (0,0) := by
      rw [← hChart]
      exact P.inverse_chart (by norm_num)
    have hzP : z ∈ P.physicalWindow := by
      change V2.MarkedAffineSplice.outputHalfPlaneCoordinate d z ∈ ball (P.anchor : ℂ) P.radius
      rw [← P.halfPlaneCoord_inverse,hInv,hCoord]
      exact mem_ball_self P.radius_pos
    obtain ⟨U,hU,hzU,hK,hUP,hUW⟩ := P.exists_physical_frameWindow F.regionOpen hz hzP
      (show P.inverse z ∈ F.region from hInv.symm ▸ hFx)
    exact ⟨U,hU,hzU,hK,Or.inr ⟨i,P,F,hFr,hUP,hUW⟩⟩

/-- Compactness selects finitely many of these actual frames. The scalar
partition sums to one on the given body, with guards equal to one nearby. -/
theorem exists_finite_graphBodyFrameCover (hn : 1 ≤ n)
    (C : ℂ → AlmostComplexStructure Fibre)
    (hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface)
    (hComp : ∀ z ∈ d.surface, (Ω₀).Compatible (C z))
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    ∃ (F : Finset K) (U : K → Set ℂ) (ρ η : F → ℂ → ℝ),
      (∀ i : F, IsOpen (U i) ∧ IsCompact (closure (U i)) ∧
        GraphBodyFrameWindow G φ labels A hSide C (U i)) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ range (ρ i) ⊆ Icc 0 1 ∧ tsupport (ρ i) ⊆ U i) ∧
      (∀ i, ContDiff ℝ ∞ (η i) ∧ range (η i) ⊆ Icc 0 1 ∧
        HasCompactSupport (η i) ∧ tsupport (η i) ⊆ U i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) ∧
      ∀ i z, z ∈ K ∩ tsupport (ρ i) → η i =ᶠ[𝓝 z] fun _ ↦ 1 := by
  classical
  choose U hU hzU hCompact hFrame using fun z : K ↦
    exists_graphBodyFrameWindow G φ labels A hSide hn C hC hComp (hKd z.property)
  have hCover : K ⊆ ⋃ i : K, U i := fun z hz ↦ mem_iUnion.2 ⟨⟨z,hz⟩,hzU ⟨z,hz⟩⟩
  obtain ⟨F,ρ,η,hρ,hη,hSum,hGuard⟩ :=
    JainFirst.Analysis.exists_finite_compact_partition_with_guard_neighborhood hK U hU hCover
  exact ⟨F,U,ρ,η,fun i ↦ ⟨hU i,hCompact i,hFrame i⟩,hρ,hη,hSum,hGuard⟩

end JainFirst.NativeInterface.PolygonBodyLocalization
