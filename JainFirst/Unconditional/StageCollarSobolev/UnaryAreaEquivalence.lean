module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryData
public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange

/-! A two-sided statement with real strip area, for transporting the
completed jet spaces in the original coordinates. -/

@[expose] public noncomputable section

open Complex Function Set MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

/-- Extend the physical inverse coordinate measurably only outside the
measured native polygon. -/
def unaryRealRead (d : PolygonDomain 1) : ℂ → ℝ × ℝ :=
  Complex.equivRealProdCLM ∘ originalUnaryMeasurableCoordinate d

/-- Extend the original chart measurably only outside the open strip. -/
def unaryComplexWrite (d : PolygonDomain 1) : ℝ × ℝ → ℂ :=
  openStrip.indicator (unaryFullStripChart d)

theorem unaryRealRead_on_disc (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ openDisc) :
    unaryRealRead d z = unaryStripCoordinate d z := by
  simp only [unaryRealRead, Function.comp_apply, originalUnaryMeasurableCoordinate,
    indicator_of_mem hz, originalUnaryComplexCoordinate, ContinuousLinearEquiv.apply_symm_apply]

theorem unaryRealRead_measurePreserving (d : PolygonDomain 1) (δ : ℝ) :
    MeasurePreserving (unaryRealRead d) (originalUnarySobolevData d δ).measure
      ((volume : Measure (ℝ × ℝ)).restrict openStrip) := by
  have hs : MeasurableSet (openStrip : Set (ℝ × ℝ)) :=
    (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).measurableSet
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage hs
  exact h.comp (measurePreserving_original_unary_coordinate d)

theorem unaryComplexWrite_unaryRealRead (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ openDisc) :
    unaryComplexWrite d (unaryRealRead d z) = z := by
  obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hz
  rw [unaryRealRead_on_disc d (unaryFullStripChart_mapsTo_openDisc d hp),
    unaryStripCoordinate_chart d (Ioo_subset_Icc_self hp), unaryComplexWrite, indicator_of_mem hp]

theorem unaryRealRead_unaryComplexWrite (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    unaryRealRead d (unaryComplexWrite d p) = p := by
  rw [unaryComplexWrite, indicator_of_mem hp,
    unaryRealRead_on_disc d (unaryFullStripChart_mapsTo_openDisc d hp),
    unaryStripCoordinate_chart d (Ioo_subset_Icc_self hp)]

theorem unaryComplexWrite_measurePreserving (d : PolygonDomain 1) (δ : ℝ) :
    MeasurePreserving (unaryComplexWrite d) ((volume : Measure (ℝ × ℝ)).restrict openStrip)
      (originalUnarySobolevData d δ).measure := by
  have hm : Measurable (unaryComplexWrite d) := by
    have hc : ContinuousOn (unaryFullStripChart d) openStrip :=
      (unaryFullStripChart_contDiffOn d).continuousOn.mono
        (fun _ hz ↦ Ioo_subset_Icc_self hz)
    classical
    have he : unaryComplexWrite d =
        openStrip.piecewise (unaryFullStripChart d) (fun _ ↦ (0 : ℂ)) := by
      funext z
      by_cases hz : z ∈ openStrip
      · rw [unaryComplexWrite, indicator_of_mem hz]
        exact (Set.piecewise_eq_of_mem openStrip (unaryFullStripChart d) (fun _ ↦ (0 : ℂ)) hz).symm
      · rw [unaryComplexWrite, indicator_of_notMem hz]
        exact (Set.piecewise_eq_of_notMem openStrip (unaryFullStripChart d) (fun _ ↦ (0 : ℂ)) hz).symm
    rw [he]
    exact hc.measurable_piecewise continuousOn_const ((isOpen_Ioo.preimage (continuous_snd :
      Continuous (Prod.snd : ℝ × ℝ → ℝ))).measurableSet)
  have h := unaryRealRead_measurePreserving d δ
  refine ⟨hm, ?_⟩
  rw [← h.map_eq, Measure.map_map hm h.measurable]
  have hae : (unaryComplexWrite d ∘ unaryRealRead d) =ᶠ[ae (originalUnarySobolevData d δ).measure] id := by
    have hr : ∀ᵐ z ∂(originalUnarySobolevData d δ).measure, z ∈ openDisc :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    filter_upwards [hr] with z hz
    exact unaryComplexWrite_unaryRealRead d hz
  rw [Measure.map_congr hae, Measure.map_id]

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryComplexWrite_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryComplexWrite_measurePreserving
