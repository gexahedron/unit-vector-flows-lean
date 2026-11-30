module

public import JainFirst.NativeInterface.PolygonInteriorBodyComposition
public import JainFirst.NativeInterface.PolygonBoundaryBodyComposition
public import JainFirst.NativeInterface.PolygonBodyValueRellich
import all JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! Actual compact residual value maps on both kinds of body chart, with
closed-strip smooth core membership supplied by the same selected geometry. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The scalar guard viewed as a map of the original fibre. -/
private def guardFibre (η : Point → ℝ) (q : Point) : V →L[ℝ] V :=
  η q • ContinuousLinearMap.id ℝ V

private theorem guardFibre_smooth {η : Point → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (guardFibre (V := V) η) := hη.smul contDiff_const

private theorem guardFibre_support (η : Point → ℝ) : tsupport (guardFibre (V := V) η) ⊆ tsupport η :=
  tsupport_smul_subset_left η (fun _ ↦ ContinuousLinearMap.id ℝ V)

namespace InteriorPatch

variable (P : InteriorPatch)

theorem exists_compactReadValue [FiniteDimensional ℝ V] (hp : 2 < p) (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hSupp : tsupport η ⊆ P.model)
    (C : Point → V →L[ℝ] W) (hC : ContinuousOn C (P.chart.symm '' P.physicalClosure))
    (hGuard : ∀ q ∈ P.model, C q ≠ 0 → η q = 1) :
    ∃ L : PolygonW1p S d F p →L[ℝ] Lp W p μ, IsCompactOperator L ∧ ∀ x,
      (L x : Point → W) =ᵐ[μ] P.model.indicator (fun q ↦ C q ((x.val (P.chart q)).1)) := by
  let K := P.chart.symm '' P.physicalClosure
  let Q : Bool → ℝ → Submodule ℝ V := fun _ _ ↦ ⊤
  have hK : IsCompact K := P.isCompact_physicalClosure.image P.chart.symm.continuous
  have hUK : P.model ⊆ K := fun q hq ↦ ⟨P.chart q,P.physical_subset_closure hq,P.chart.symm_apply_apply q⟩
  have hG : MapsTo P.chart K d.surface := by
    rintro _ ⟨z,hz,rfl⟩
    rw [P.chart.apply_symm_apply]
    exact P.physicalClosure_subset_surface d hz
  obtain ⟨R,hR⟩ := P.exists_readW1p (p := (p : ℝ≥0∞)) (guardFibre η) (guardFibre_smooth hη)
    ((guardFibre_support η).trans hSupp) hS F Q
  have hR' := fun x ↦ P.read_value_ae F Q (guardFibre η) R hR x
  have hWeight := hS.2.2.1.continuousOn.comp P.chart.continuous.continuousOn hG
  have hBound := memLp_top_indicator_of_compact_continuousOn hK
    P.isOpen_model.measurableSet hUK μ (hWeight.smul hC)
  exact exists_compactGuardedBodyRead hp hS F Q hK hUK P.chart (hG.mono_left hUK) η R
    (fun x ↦ by simpa only [guardFibre,smul_apply,ContinuousLinearMap.id_apply] using hR' x)
    C hBound hGuard

theorem exists_compactWriteValue [FiniteDimensional ℝ W] (hp : 2 < p) (hS : S.Valid d)
    (Q : Bool → ℝ → Submodule ℝ W)
    (C : ℂ → W →L[ℝ] V) (hC : ContinuousOn C P.physicalClosure) :
    ∃ L : StripW1p 0 Q p →L[ℝ] PolygonLp (V := V) S p, IsCompactOperator L ∧ ∀ x,
      (L x : ℂ → V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
        (fun z ↦ C z ((x.val (P.chart.symm z)).1)) := by
  have hCont : Continuous (fun z : ℂ ↦ |(P.chart.symm z).1|) :=
    (continuous_fst.comp P.chart.symm.continuous).abs
  obtain ⟨r,hr⟩ := P.isCompact_physicalClosure.exists_bound_of_continuousOn hCont.continuousOn
  have hWin : MapsTo P.chart.symm (P.physical : Set ℂ) {q : Point | |q.1| ≤ r} := by
    intro z hz
    simpa only [mem_ofPred_eq,Real.norm_eq_abs,abs_abs] using hr z (P.physical_subset_closure hz)
  obtain ⟨c,hc,hMap⟩ := P.exists_writeMeasureBound hS
  exact exists_compactBodyWriteValue hp Q P.physical.isOpen.measurableSet P.chart.symm
    P.chart.symm.continuous.measurable hWin hc hMap C
    (memLp_top_indicator_of_compact_continuousOn P.isCompact_physicalClosure
      P.physical.isOpen.measurableSet P.physical_subset_closure S.measure hC)

end InteriorPatch

namespace BoundaryPatch

variable {i : Fin (n+1)} (P : BoundaryPatch d i)

theorem exists_compactReadValue [FiniteDimensional ℝ V] (hp : 2 < p) (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V)
    (η : Point → ℝ) (hη : ContDiff ℝ ∞ η) (hSupp : tsupport η ⊆ P.modelWindow)
    (C : Point → V →L[ℝ] W) (hC : ContinuousOn C P.modelCompact)
    (hGuard : ∀ q ∈ P.modelInterior, C q ≠ 0 → η q = 1) :
    ∃ L : PolygonW1p S d F p →L[ℝ] Lp W p μ, IsCompactOperator L ∧ ∀ x,
      (L x : Point → W) =ᵐ[μ] P.modelInterior.indicator (fun q ↦ C q ((x.val (P.chart q)).1)) := by
  let Q : Bool → ℝ → Submodule ℝ V := fun _ _ ↦ ⊤
  have hUK := P.modelInterior_subset_surface.trans P.modelSurface_subset_compact
  have hG := P.chart_mapsTo_compactSurface
  have hBound := memLp_top_indicator_of_compact_continuousOn P.isCompact_modelCompact
    P.isOpen_modelInterior.measurableSet hUK μ
    ((hS.2.2.1.continuousOn.comp (P.chart_and_derivative_contDiffOn).1.continuousOn hG).smul hC)
  obtain ⟨R,hR⟩ := P.exists_readW1p (p := (p : ℝ≥0∞)) (guardFibre η)
    (guardFibre_smooth hη).contDiffOn ((guardFibre_support η).trans hSupp) hS F Q
    (fun _ _ _ _ ↦ Submodule.mem_top)
  have hR' := fun x ↦ P.read_value_ae F Q (guardFibre η) R hR x
  exact exists_compactGuardedBodyRead hp hS F Q P.isCompact_modelCompact hUK P.chart (hG.mono_left hUK)
    η R (fun x ↦ by simpa only [guardFibre,smul_apply,ContinuousLinearMap.id_apply] using hR' x)
    C hBound hGuard

theorem exists_compactWriteValue [FiniteDimensional ℝ W] (hp : 2 < p) (hS : S.Valid d)
    (Q : Bool → ℝ → Submodule ℝ W)
    (C : ℂ → W →L[ℝ] V) (hC : ContinuousOn C P.physicalCompact) :
    ∃ L : StripW1p 0 Q p →L[ℝ] PolygonLp (V := V) S p, IsCompactOperator L ∧ ∀ x,
      (L x : ℂ → V) =ᵐ[S.measure] P.physicalInterior.indicator
        (fun z ↦ C z ((x.val (P.inverse z)).1)) := by
  have hCont : ContinuousOn (fun z : ℂ ↦ |(P.inverse z).1|) P.physicalCompact :=
    (continuous_fst.comp_continuousOn (P.inverse_and_derivative_contDiffOn).1.continuousOn).abs
  have hS' : P.physicalInterior ⊆ P.physicalCompact := fun z hz ↦
    P.physicalWindow_surface_subset_compact ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩
  obtain ⟨r,hr⟩ := P.isCompact_physicalCompact.exists_bound_of_continuousOn hCont
  have hWin : MapsTo P.inverse P.physicalInterior {q : Point | |q.1| ≤ r} := by
    intro z hz
    simpa only [mem_ofPred_eq,Real.norm_eq_abs,abs_abs] using hr z (hS' hz)
  obtain ⟨c,hc,hMap⟩ := P.exists_writeMeasureBound hS
  exact exists_compactBodyWriteValue hp Q P.isOpen_physicalInterior.measurableSet P.inverse
    P.inverse_measurable hWin hc hMap C (memLp_top_indicator_of_compact_continuousOn
      P.isCompact_physicalCompact P.isOpen_physicalInterior.measurableSet hS' S.measure hC)

end BoundaryPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
