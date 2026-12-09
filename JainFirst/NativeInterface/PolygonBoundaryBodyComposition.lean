module

public import JainFirst.NativeInterface.PolygonBodyPullbackComposition
public import JainFirst.NativeInterface.PolygonBoundaryBodyWrite
public import JainFirst.NativeInterface.PolygonBoundaryBodyRead
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! The exact target and weighted source compositions for one labelled
boundary-side chart of the original polygon. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {i : Fin (n+1)} {S : SobolevData} (P : BoundaryPatch d i)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Read and insert an equation coefficient with bounded fibre
multipliers through the actual one-side Cayley patch. -/
theorem exists_targetReadWrite (hS : S.Valid d)
    (A : Point → V →L[ℝ] W) (B : ℂ → W →L[ℝ] V)
    (hA : ContinuousOn A P.modelCompact) (hB : ContinuousOn B P.physicalCompact) :
    ∃ (R : PolygonLp (V := V) S p →L[ℝ] Lp W p μ)
      (L : Lp W p μ →L[ℝ] PolygonLp (V := V) S p),
      (∀ x, (R x : Point → W) =ᵐ[μ] P.modelInterior.indicator (fun q ↦ A q (x (P.chart q)))) ∧
      (∀ y, (L y : ℂ → V) =ᵐ[S.measure]
        P.physicalInterior.indicator (fun z ↦ B z (y (P.inverse z)))) ∧
      ∀ x, (L (R x) : ℂ → V) =ᵐ[S.measure]
        P.physicalInterior.indicator (fun z ↦ B z (A (P.inverse z) (x z))) := by
  have hSub : P.physicalInterior ⊆ P.physicalCompact := fun z hz ↦
    P.physicalWindow_surface_subset_compact ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩
  obtain ⟨c,hc,hRead⟩ := P.exists_readMeasureBound hS
  obtain ⟨R,hR⟩ := exists_localLpCoefficientPullback (p := p) μ S.measure P.modelInterior
    P.isOpen_modelInterior.measurableSet P.chart P.chart_measurable hc hRead A
    (memLp_top_indicator_of_compact_continuousOn P.isCompact_modelCompact
      P.isOpen_modelInterior.measurableSet (P.modelInterior_subset_surface.trans P.modelSurface_subset_compact) μ hA)
  obtain ⟨c',hc',hWrite⟩ := P.exists_writeMeasureBound hS
  obtain ⟨L,hL⟩ := exists_localLpCoefficientPullback (p := p) S.measure μ P.physicalInterior
    P.isOpen_physicalInterior.measurableSet P.inverse P.inverse_measurable hc' hWrite B
    (memLp_top_indicator_of_compact_continuousOn P.isCompact_physicalCompact
      P.isOpen_physicalInterior.measurableSet hSub S.measure hB)
  have hQ : QuasiMeasurePreserving P.inverse (S.measure.restrict P.physicalInterior) μ :=
    ⟨P.inverse_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hWrite⟩
  refine ⟨R,L,hR,hL,fun x ↦ ?_⟩
  exact localizedPullback_comp_ae (g := P.chart) P.isOpen_physicalInterior.measurableSet hQ P.inverse_mapsTo_interior
    (fun z hz ↦ P.chart_inverse (DiscBoundaryExpansion.openDisc_subset_surface d hz.2)) (hR x) (hL (R x))

theorem read_value_ae (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (A : Point → V →L[ℝ] W)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ]
      P.modelInterior.indicator (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))))
    (x : PolygonW1p S d F p) :
    (fun q ↦ ((R x).val q).1) =ᵐ[μ]
      P.modelInterior.indicator (fun q ↦ (S.weight (P.chart q))⁻¹ • A q ((x.val (P.chart q)).1)) := by
  filter_upwards [hR x] with q hq
  have he := congrArg Prod.fst hq
  by_cases hqU : q ∈ P.modelInterior
  · simpa only [indicator_of_mem hqU,P.readJetCoefficient_apply,withinFibreJetField_apply,
      polygonEuclideanJetCoefficient_apply,Prod.smul_fst,map_smul] using he
  · simpa only [indicator_of_notMem hqU,Prod.fst_zero] using he

/-- The first slot of the original weighted Sobolev section is unchanged
apart from the actual product of the guarded fibre maps. -/
theorem write_read_value_ae (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (A : Point → V →L[ℝ] W) (B : Point → W →L[ℝ] V)
    (R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p)
    (L : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p)
    (hR : ∀ x, ((R x).val : Point → Jet W) =ᵐ[μ]
      P.modelInterior.indicator (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))))
    (hL : ∀ x, ((L x).val : ℂ → Jet V) =ᵐ[S.measure]
      P.physicalInterior.indicator (fun z ↦ P.writeJetCoefficient (S := S) B z (x.val (P.inverse z))))
    (x : PolygonW1p S d F p) :
    (fun z ↦ ((L (R x)).val z).1) =ᵐ[S.measure] P.physicalInterior.indicator
      (fun z ↦ B (P.inverse z) (A (P.inverse z) ((x.val z).1))) := by
  obtain ⟨c,_,hMeasure⟩ := P.exists_writeMeasureBound hS
  have hQ : QuasiMeasurePreserving P.inverse (S.measure.restrict P.physicalInterior) μ :=
    ⟨P.inverse_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hMeasure⟩
  apply weightedValue_localizedPullback_comp_ae (g := P.chart) P.isOpen_physicalInterior.measurableSet hQ
    P.inverse_mapsTo_interior
    (fun z hz ↦ P.chart_inverse (DiscBoundaryExpansion.openDisc_subset_surface d hz.2))
    (fun z hz ↦ (hS.2.2.2.2.2 z (DiscBoundaryExpansion.openDisc_subset_surface d hz.2)).1.ne')
  · exact P.read_value_ae F Q A R hR x
  · filter_upwards [hL (R x)] with z hz
    have he := congrArg Prod.fst hz
    by_cases hzU : z ∈ P.physicalInterior
    · simpa only [indicator_of_mem hzU,P.writeJetCoefficient_apply,withinFibreJetField_apply,
        Prod.smul_fst] using he
    · simpa only [indicator_of_notMem hzU,Prod.fst_zero] using he

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
