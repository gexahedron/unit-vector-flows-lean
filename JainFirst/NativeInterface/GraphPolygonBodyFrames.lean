module

public import JainFirst.NativeInterface.PolygonBoundaryBodyPatch
public import JainFirst.NativeInterface.PolygonInteriorPatch
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTraceSpan
public import JainFirst.Native.StripAnalysis.LocalVariableBoundaryFrame
public import JainFirst.Native.StripAnalysis.LocalFrameRestriction
public import JainFirst.Native.StripAnalysis.OrthogonalCoreModel
import all JainFirst.Native.StripAnalysis.OrthogonalCoreModel

/-! Local body frames are obtained from the actual graph trace planes
and the compatible centered complex structure. -/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "Point" => (ℝ × ℝ)

section GraphBoundary

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ω₀" => GraphPolygonReferenceField.modelSymplecticForm u

/-- The lower plane is the actual chosen labelled trace. The unused upper
edge lies outside the Cayley window. -/
def BoundaryPatch.graphPlanes {i : Fin (n+1)} (P : BoundaryPatch d i) :
    Bool → ℝ → Submodule ℝ Fibre :=
  fun b s ↦ A.planes G φ labels hSide i (P.chart (s,if b then 1 else 0))

/-- Every actual graph side has an exact local frame into a transverse
constant model, within its genuine half-disc chart. -/
theorem BoundaryPatch.exists_graph_coreFrame {i : Fin (n+1)} (P : BoundaryPatch d i)
    (C : ℂ → AlmostComplexStructure Fibre)
    (hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface)
    (hComp : ∀ z ∈ d.surface, (Ω₀).Compatible (C z)) :
    ∃ F : StripTransverseLocalFrame (P.graphPlanes G φ labels A hSide)
        (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) 0,
      (0,0) ∈ F.region ∧ F.region ⊆ P.modelWindow := by
  have hx : ((0,0) : Point) ∈ P.modelWindow := by
    change Complex.equivRealProdCLM.symm (0 : Point) + (P.anchor : ℂ) ∈
      ball (P.anchor : ℂ) P.radius
    simpa only [map_zero,zero_add] using mem_ball_self P.radius_pos
  let I : Set ℝ := (fun s : ℝ ↦ (s,(0 : ℝ))) ⁻¹' P.modelWindow
  have hg : ContDiff ℝ ∞ (fun s : ℝ ↦ (s,(0 : ℝ))) := contDiff_id.prodMk contDiff_const
  have hI : IsOpen I := P.isOpen_modelWindow.preimage hg.continuous
  have hγ : ContDiffOn ℝ ∞ (fun s : ℝ ↦ P.chart (s,0)) I :=
    (show ContDiffOn ℝ ∞ P.chart P.modelWindow from
      fun q hq ↦ (P.chart_contDiffAt hq).contDiffWithinAt).comp hg.contDiffOn (fun _ hs ↦ hs)
  obtain ⟨m,q,hq,hSpan⟩ := A.exists_traceSpan_comp G φ labels hSide i hγ
    (fun s hs ↦ P.chart_mapsTo_side hs)
  have hL (s : ℝ) (hs : s ∈ I) :
      (Ω₀).IsLagrangian (P.graphPlanes G φ labels A hSide false s) :=
    A.planes_isLagrangian G φ labels hSide (P.chart_mapsTo_side hs)
  have hComp₀ := hComp (P.chart (0,0))
    (d.side_subset_surface i (P.chart_mapsTo_side hx))
  let c := StripTransverseModel.orthogonalCore hComp₀ (hL 0 hx)
  have hJC : ContDiffOn ℝ ∞
      (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) (P.modelWindow ∩ closedStrip) :=
    hC.comp (fun q hq ↦ (P.chart_contDiffAt hq.1).contDiffWithinAt) P.chart_mapsTo_surface
  obtain ⟨F,hFc,hFx⟩ := exists_variablePrincipal_boundary_coreFrame_of_spanning_form_on
    c (Ω₀) (P.graphPlanes G φ labels A hSide) (fun q ↦ C (P.chart q)) false 0
    P.isOpen_modelWindow hx hJC hI hx hComp₀ hL q hq hSpan (le_refl 0)
  exact ⟨F.restrict (F.region ∩ P.modelWindow)
    (F.regionOpen.inter P.isOpen_modelWindow) inter_subset_left,
    ⟨hFx,hx⟩,inter_subset_right⟩

end GraphBoundary

section Interior

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} {d : Domain n}

/-- Interior windows require no artificial physical boundary condition.
A fixed Lagrangian plane supplies a transverse comparison model. -/
theorem InteriorPatch.exists_compatible_coreFrame (P : InteriorPatch)
    (form : SymplecticForm W) (L : Submodule ℝ W) (hL : form.IsLagrangian L)
    (C : ℂ → AlmostComplexStructure W)
    (hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface)
    (hComp : ∀ z ∈ d.surface, form.Compatible (C z)) :
    ∃ F : StripTransverseLocalFrame (fun _ _ ↦ (⊤ : Submodule ℝ W))
        (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) 0,
      (0,1/2) ∈ F.region ∧ F.region ⊆ P.model := by
  have hx : ((0,1/2) : Point) ∈ P.model := by
    change P.chart (0,1/2) ∈ P.physical
    simpa [P.chart_apply] using P.center_mem_physical
  have hMap : MapsTo P.chart P.model d.surface :=
    fun q hq ↦ P.physicalClosure_subset_surface d (P.physical_subset_closure hq)
  let c := StripTransverseModel.orthogonalCore (hComp _ (hMap hx)) hL
  have hJC : ContDiffOn ℝ ∞
      (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q))) (P.model ∩ closedStrip) :=
    hC.comp P.chart_contDiff.contDiffOn (fun q hq ↦ hMap hq.1)
  obtain ⟨F,hFc,hFx⟩ := exists_variablePrincipal_interior_coreFrame c
    (fun _ _ ↦ (⊤ : Submodule ℝ W)) (stripAlmostComplexPrincipal (fun q ↦ C (P.chart q)))
    P.isOpen_model P.model_subset_openStrip hx hJC
    (fun q _ ↦ (C (P.chart q)).toContinuousLinearMap_mul_self)
    (ContinuousLinearEquiv.refl ℝ W) (fun _ ↦ rfl) (le_refl 0)
  exact ⟨F.restrict (F.region ∩ P.model) (F.regionOpen.inter P.isOpen_model) inter_subset_left,
    ⟨hFx,hx⟩,inter_subset_right⟩

end Interior

end JainFirst.NativeInterface.PolygonBodyLocalization
