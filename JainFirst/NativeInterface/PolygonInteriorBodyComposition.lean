module

public import JainFirst.NativeInterface.PolygonBodyPullbackComposition
public import JainFirst.NativeInterface.PolygonInteriorSobolevWrite
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! The exact interior target maps and the first-slot composition of
the actual Sobolev maps on the original weighted polygon. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch

open Floer V2
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData} (P : InteriorPatch)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem chart_symm_mapsTo_model : MapsTo P.chart.symm (P.physical : Set ℂ) P.model := by
  intro z hz
  change P.chart (P.chart.symm z) ∈ (P.physical : Set ℂ)
  rwa [P.chart.apply_symm_apply]

/-- The target map uses the physical coefficient on the strip window and
its reverse on the physical window, with zero extension in both measures. -/
theorem exists_targetReadWrite (hS : S.Valid d)
    (A : Point → V →L[ℝ] W) (B : ℂ → W →L[ℝ] V)
    (hA : ContinuousOn A (P.chart.symm '' P.physicalClosure))
    (hB : ContinuousOn B P.physicalClosure) :
    ∃ (R : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
      (L : Lp W p μ →L[ℝ] PolygonLp (V := V) S p),
      (∀ x, (R x : Point → W) =ᵐ[μ] P.model.indicator (fun q ↦ A q (x (P.chart q)))) ∧
      (∀ y, (L y : ℂ → V) =ᵐ[S.measure]
        (P.physical : Set ℂ).indicator (fun z ↦ B z (y (P.chart.symm z)))) ∧
      ∀ x, (L (R x) : ℂ → V) =ᵐ[S.measure]
        (P.physical : Set ℂ).indicator (fun z ↦ B z (A (P.chart.symm z) (x z))) := by
  obtain ⟨c,hc,hμ⟩ := exists_polygonCompact_measureLower hS P.isCompact_physicalClosure
    (P.physicalClosure_subset_surface d) P.physical_subset_closure P.physical_subset_openDisc
  have hRead : ((μ).restrict P.model).map P.chart ≤ c • S.measure := by
    rw [P.chart_measurePreserving_model.map_eq]
    exact hμ
  have hm : P.model ⊆ P.chart.symm '' P.physicalClosure := fun q hq ↦
    ⟨P.chart q,P.physical_subset_closure hq,P.chart.symm_apply_apply q⟩
  obtain ⟨R,hR⟩ := exists_localLpCoefficientPullback (p := p) μ S.measure P.model
    P.isOpen_model.measurableSet P.chart P.chart.continuous.measurable hc hRead A
    (memLp_top_indicator_of_compact_continuousOn
      (P.isCompact_physicalClosure.image P.chart.symm.continuous) P.isOpen_model.measurableSet hm μ hA)
  obtain ⟨c',hc',hWrite⟩ := P.exists_writeMeasureBound hS
  obtain ⟨L,hL⟩ := exists_localLpCoefficientPullback (p := p) S.measure μ
    (P.physical : Set ℂ) P.physical.isOpen.measurableSet P.chart.symm P.chart.symm.continuous.measurable
    hc' hWrite B (memLp_top_indicator_of_compact_continuousOn P.isCompact_physicalClosure
      P.physical.isOpen.measurableSet P.physical_subset_closure S.measure hB)
  have hQ : QuasiMeasurePreserving P.chart.symm (S.measure.restrict (P.physical : Set ℂ)) μ :=
    ⟨P.chart.symm.continuous.measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hWrite⟩
  refine ⟨R,L,hR,hL,fun x ↦ ?_⟩
  exact localizedPullback_comp_ae P.physical.isOpen.measurableSet hQ P.chart_symm_mapsTo_model
    (fun z _ ↦ P.chart.apply_symm_apply z) (hR x) (hL (R x))

theorem read_value_ae (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (A : Point → V →L[ℝ] W)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ] fun q ↦ stripFibreJetField A q
      (P.model.indicator (fun r ↦ modelAxes
        (polygonEuclideanJetCoefficient S (P.chart r) (x.val (P.chart r)))) q))
    (x : PolygonW1p S d F p) :
    (fun q ↦ ((R x).val q).1) =ᵐ[μ]
      P.model.indicator (fun q ↦ (S.weight (P.chart q))⁻¹ • A q ((x.val (P.chart q)).1)) := by
  filter_upwards [hR x] with q hq
  have he := congrArg Prod.fst hq
  by_cases hqU : q ∈ P.model
  · simpa only [indicator_of_mem hqU,stripFibreJetField_apply,modelAxes_apply,
      polygonEuclideanJetCoefficient_apply,Prod.smul_fst,map_smul] using he
  · simpa only [indicator_of_notMem hqU,map_zero,Prod.fst_zero] using he

/-- The value slot gives the literal guarded cut composition, with the
polygon weight restored and all formulas evaluated in the original norm. -/
theorem write_read_value_ae (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (A : Point → V →L[ℝ] W) (B : Point → W →L[ℝ] V)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (L : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ] fun q ↦ stripFibreJetField A q
        (P.model.indicator (fun r ↦ modelAxes
          (polygonEuclideanJetCoefficient S (P.chart r) (x.val (P.chart r)))) q))
    (hL : ∀ x, ((L x).val : ℂ → Jet V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
      (fun z ↦ weightedFromModel S z
        (stripFibreJetField B (P.chart.symm z) (x.val (P.chart.symm z)))))
    (x : PolygonW1p S d F p) :
    (fun z ↦ ((L (R x)).val z).1) =ᵐ[S.measure] (P.physical : Set ℂ).indicator
      (fun z ↦ B (P.chart.symm z) (A (P.chart.symm z) ((x.val z).1))) := by
  obtain ⟨c,_,hMeasure⟩ := P.exists_writeMeasureBound hS
  have hQ : QuasiMeasurePreserving P.chart.symm (S.measure.restrict (P.physical : Set ℂ)) μ :=
    ⟨P.chart.symm.continuous.measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hMeasure⟩
  apply weightedValue_localizedPullback_comp_ae P.physical.isOpen.measurableSet hQ P.chart_symm_mapsTo_model
    (fun z _ ↦ P.chart.apply_symm_apply z)
    (fun z hz ↦ (hS.2.2.2.2.2 z (P.physicalClosure_subset_surface d
      (P.physical_subset_closure hz))).1.ne')
  · exact P.read_value_ae F Q A R hR x
  · filter_upwards [hL (R x)] with z hz
    have he := congrArg Prod.fst hz
    by_cases hzU : z ∈ (P.physical : Set ℂ)
    · simpa only [indicator_of_mem hzU,weightedFromModel_apply,stripFibreJetField_apply,
        Prod.smul_fst] using he
    · simpa only [indicator_of_notMem hzU,Prod.fst_zero] using he

end JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch
