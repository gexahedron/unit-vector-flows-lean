module

public import JainFirst.Floer.UnaryStripFullChart
public import Mathlib.MeasureTheory.Function.Jacobian
import JainFirst.DiscBoundaryExpansionEmbedding

/-! Exact change of variables for the actual native unary chart.
Taking area density from the true inverse Jacobian pulls the polygon
source back to ordinary flat area on the original physical strip.
This supplies the measure leg of the collar source norm comparison. -/

@[expose] public noncomputable section

open Complex Filter Function Set MeasureTheory
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

/-- The actual inverse unary chart in real-area-preserving complex coordinates. -/
def originalUnaryComplexCoordinate (d : PolygonDomain 1) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (unaryStripCoordinate d z)

/-- The literal inverse-Jacobian density, not area of a separately
selected native strip chart. -/
def originalUnaryAreaDensity (d : PolygonDomain 1) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ (originalUnaryComplexCoordinate d) z).det|

/-- Globally measurable extension used only outside the measured open disc. -/
def originalUnaryMeasurableCoordinate (d : PolygonDomain 1) : ℂ → ℂ :=
  openDisc.indicator (originalUnaryComplexCoordinate d)

private theorem unaryCoordinate_contDiffAt (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) : ContDiffAt ℝ ∞ (originalUnaryComplexCoordinate d) z :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (unaryStripCoordinate_contDiffAt d hz)

private theorem unaryMeasurableCoordinate_measurable (d : PolygonDomain 1) :
    Measurable (originalUnaryMeasurableCoordinate d) := by
  classical
  have hc : ContinuousOn (originalUnaryComplexCoordinate d) openDisc := fun z hz ↦
    (unaryCoordinate_contDiffAt d (DiscBoundaryExpansion.openDisc_subset_surface d hz)).continuousAt.continuousWithinAt
  exact hc.measurable_piecewise continuousOn_const Metric.isOpen_ball.measurableSet

private theorem unaryMeasurableCoordinate_image (d : PolygonDomain 1) :
    originalUnaryMeasurableCoordinate d '' openDisc =
      Complex.equivRealProdCLM ⁻¹' openStrip := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hw
    rw [originalUnaryMeasurableCoordinate, indicator_of_mem
      (unaryFullStripChart_mapsTo_openDisc d hp), originalUnaryComplexCoordinate,
      unaryStripCoordinate_chart d (Ioo_subset_Icc_self hp)]
    exact hp
  · intro hz
    let p : ℝ × ℝ := Complex.equivRealProdCLM z
    have hp : p ∈ openStrip := hz
    have ht := unaryFullStripChart_mapsTo_openDisc d hp
    refine ⟨unaryFullStripChart d p,ht,?_⟩
    rw [originalUnaryMeasurableCoordinate,indicator_of_mem ht,originalUnaryComplexCoordinate,
      unaryStripCoordinate_chart d (Ioo_subset_Icc_self hp)]
    exact Complex.equivRealProdCLM.symm_apply_apply z

/-- Change of variables on the entire original source. Both sides
retain exactly the original punctured disc and open real strip;
there is no bounded-density approximation to the Jacobian. -/
theorem measurePreserving_original_unary_coordinate (d : PolygonDomain 1) :
    MeasurePreserving (originalUnaryMeasurableCoordinate d)
      (((volume : Measure ℂ).withDensity (originalUnaryAreaDensity d)).restrict openDisc)
      ((volume : Measure ℂ).restrict (Complex.equivRealProdCLM ⁻¹' openStrip)) := by
  let f := originalUnaryMeasurableCoordinate d
  let g := originalUnaryComplexCoordinate d
  let A (z : ℂ) := fderiv ℝ g z
  have hopen : IsOpen (openDisc : Set ℂ) := Metric.isOpen_ball
  have hi : InjOn f openDisc := by
    intro z hz w hw h
    have hF : g z = g w := by
      simpa only [f, originalUnaryMeasurableCoordinate,indicator_of_mem hz,indicator_of_mem hw] using h
    have hC := Complex.equivRealProdCLM.symm.injective hF
    exact (unaryStripChart_coordinate d (DiscBoundaryExpansion.openDisc_subset_surface d hz)).symm.trans
      ((congrArg (unaryFullStripChart d) hC).trans
        (unaryStripChart_coordinate d (DiscBoundaryExpansion.openDisc_subset_surface d hw)))
  have hd (z : ℂ) (hz : z ∈ openDisc) : HasFDerivWithinAt f (A z) openDisc z := by
    have h := (unaryCoordinate_contDiffAt d
      (DiscBoundaryExpansion.openDisc_subset_surface d hz)).differentiableAt (by simp)
    have hEq : f =ᶠ[nhds z] g := by
      filter_upwards [hopen.mem_nhds hz] with u hu
      exact indicator_of_mem hu _
    exact (h.hasFDerivAt.congr_of_eventuallyEq hEq).hasFDerivWithinAt
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℂ))
    (f' := A) hopen.measurableSet.nullMeasurableSet hd hi
  refine ⟨unaryMeasurableCoordinate_measurable d,?_⟩
  rw [restrict_withDensity hopen.measurableSet]
  change Measure.map (originalUnaryMeasurableCoordinate d)
    ((volume.restrict openDisc).withDensity
      (fun z ↦ ENNReal.ofReal |(fderiv ℝ (originalUnaryComplexCoordinate d) z).det|)) =
      volume.restrict (Complex.equivRealProdCLM ⁻¹' openStrip)
  simpa only [g,A,f,unaryMeasurableCoordinate_image d] using h

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.measurePreserving_original_unary_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.measurePreserving_original_unary_coordinate
