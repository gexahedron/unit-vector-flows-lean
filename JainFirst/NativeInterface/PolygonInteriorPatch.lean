module

public import JainFirst.NativeInterface.PolygonBodyLpPullback
public import JainFirst.NativeInterface.V2.Strips
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod

/-! Actual affine strip coordinates on compact interior polygon windows. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- A physical closed ball in the open disc. Its radius places the entire
corresponding strip window strictly between the two sides. -/
structure InteriorPatch where
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_half : radius < 1 / 2
  closedBall_subset : closedBall center radius ⊆ Floer.openDisc

namespace InteriorPatch

theorem exists_center {z : ℂ} (hz : z ∈ Floer.openDisc) :
    ∃ P : InteriorPatch, P.center = z := by
  obtain ⟨ε, hε, hεz⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  let r : ℝ := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hrT : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨⟨z, r, hr, hrT, (closedBall_subset_ball hrε).trans hεz⟩, rfl⟩

variable (P : InteriorPatch)

def physical : Opens ℂ := ⟨ball P.center P.radius, isOpen_ball⟩

def physicalClosure : Set ℂ := closedBall P.center P.radius

theorem isCompact_physicalClosure : IsCompact P.physicalClosure := isCompact_closedBall _ _

theorem physical_subset_closure : (P.physical : Set ℂ) ⊆ P.physicalClosure :=
  ball_subset_closedBall

theorem physical_subset_openDisc : (P.physical : Set ℂ) ⊆ Floer.openDisc :=
  P.physical_subset_closure.trans P.closedBall_subset

theorem physicalClosure_subset_surface {n : ℕ} (d : Domain n) :
    P.physicalClosure ⊆ d.surface :=
  P.closedBall_subset.trans (DiscBoundaryExpansion.openDisc_subset_surface d)

theorem center_mem_physical : P.center ∈ P.physical := mem_ball_self P.radius_pos

/-- The physical chart sends the model point ((0,1/2)) to the specified
interior center and has a global affine inverse. -/
def chart : Point ≃ₜ ℂ :=
  (Homeomorph.addRight (Complex.equivRealProdCLM P.center - (0, 1 / 2))).trans
    Complex.equivRealProdCLM.symm.toHomeomorph

theorem chart_apply (q : Point) :
    P.chart q = Complex.equivRealProdCLM.symm (q - (0, 1 / 2)) + P.center := by
  change Complex.equivRealProdCLM.symm (q + (Complex.equivRealProdCLM P.center - (0, 1 / 2))) = _
  rw [show q + (Complex.equivRealProdCLM P.center - (0, 1 / 2)) =
    (q - (0, 1 / 2)) + Complex.equivRealProdCLM P.center by abel,
    map_add, Complex.equivRealProdCLM.symm_apply_apply]

theorem chart_symm_apply (z : ℂ) :
    P.chart.symm z = Complex.equivRealProdCLM (z - P.center) + (0, 1 / 2) := by
  apply P.chart.injective
  rw [P.chart.apply_symm_apply, P.chart_apply, add_sub_cancel_right,
    Complex.equivRealProdCLM.symm_apply_apply, sub_add_cancel]

theorem chart_contDiff : ContDiff ℝ ∞ P.chart := by
  rw [show (P.chart : Point → ℂ) = _ from funext P.chart_apply]
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

theorem chart_symm_contDiff : ContDiff ℝ ∞ P.chart.symm := by
  rw [show (P.chart.symm : ℂ → Point) = _ from funext P.chart_symm_apply]
  exact (Complex.equivRealProdCLM.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const

theorem chart_hasFDerivAt (q : Point) :
    HasFDerivAt P.chart Complex.equivRealProdCLM.symm.toContinuousLinearMap q := by
  rw [show (P.chart : Point → ℂ) = _ from funext P.chart_apply]
  simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp q
      ((hasFDerivAt_id q).sub_const (0, 1 / 2))).add_const P.center

theorem chart_symm_hasFDerivAt (z : ℂ) :
    HasFDerivAt P.chart.symm Complex.equivRealProdCLM.toContinuousLinearMap z := by
  rw [show (P.chart.symm : ℂ → Point) = _ from funext P.chart_symm_apply]
  simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using
    (Complex.equivRealProdCLM.hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const P.center)).add_const (0, 1 / 2)

theorem chart_measurePreserving : MeasurePreserving P.chart volume volume := by
  have h := MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod
  let b := Complex.equivRealProdCLM P.center - (0, 1 / 2)
  have hReal (a : ℝ) : MeasurePreserving (fun x : ℝ ↦ x + a) volume volume := by
    simpa only [add_comm a] using measurePreserving_add_left (volume : Measure ℝ) a
  have hb : MeasurePreserving (fun q : Point ↦ q + b) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (hReal b.1).prod (hReal b.2)
  exact h.comp hb

def model : Set Point := P.chart ⁻¹' (P.physical : Set ℂ)

theorem isOpen_model : IsOpen P.model := P.physical.isOpen.preimage P.chart.continuous

theorem model_subset_openStrip : P.model ⊆ Floer.openStrip := by
  intro q hq
  have h : ‖P.chart q - P.center‖ < P.radius := by
    change P.chart q ∈ ball P.center P.radius at hq
    rwa [mem_ball, dist_eq_norm] at hq
  have him : (P.chart q - P.center).im = q.2 - 1 / 2 := by
    rw [P.chart_apply, add_sub_cancel_right]
    rfl
  have ht : |q.2 - 1 / 2| < 1 / 2 := by
    rw [← him]
    exact ((Complex.abs_im_le_norm _).trans_lt h).trans P.radius_lt_half
  exact ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩

theorem chart_measurePreserving_model :
    MeasurePreserving P.chart ((μStrip).restrict P.model) (volume.restrict (P.physical : Set ℂ)) := by
  rw [Measure.restrict_restrict_of_subset P.model_subset_openStrip]
  exact P.chart_measurePreserving.restrict_preimage_emb
    P.chart.toMeasurableEquiv.measurableEmbedding (P.physical : Set ℂ)

theorem chart_symm_measurePreserving_model :
    MeasurePreserving P.chart.symm (volume.restrict (P.physical : Set ℂ)) ((μStrip).restrict P.model) :=
  MeasurePreserving.symm P.chart.toMeasurableEquiv P.chart_measurePreserving_model

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Read from physical unweighted coordinates into the standard strip, with
zero extension outside the translated interior window. -/
theorem exists_readWindowLp :
    ∃ L : Lp V p (volume.restrict (P.physical : Set ℂ)) →L[ℝ] Lp V p μStrip,
      ∀ v, (L v : Point → V) =ᵐ[μStrip] P.model.indicator (fun q ↦ v (P.chart q)) :=
  exists_localLpPullback μStrip _ P.model P.isOpen_model.measurableSet
    P.chart P.chart.continuous.measurable ENNReal.one_ne_top
    (by rw [P.chart_measurePreserving_model.map_eq, one_smul])

variable {n : ℕ} {d : Domain n} {S : SobolevData}

/-- Read an equation coefficient in the original weighted polygon measure. -/
theorem exists_readLp (hS : S.Valid d) :
    ∃ L : PolygonLp (V := V) S p →L[ℝ] Lp V p μStrip, ∀ v,
      (L v : Point → V) =ᵐ[μStrip] P.model.indicator (fun q ↦ v (P.chart q)) := by
  obtain ⟨C,hC,hμ⟩ := exists_polygonCompact_measureLower hS P.isCompact_physicalClosure
    (P.physicalClosure_subset_surface d) P.physical_subset_closure P.physical_subset_openDisc
  exact exists_localLpPullback μStrip S.measure P.model P.isOpen_model.measurableSet
    P.chart P.chart.continuous.measurable hC (by rw [P.chart_measurePreserving_model.map_eq]; exact hμ)

/-- The affine inverse transports the actual local polygon measure to a
bounded multiple of the model measure. -/
theorem exists_writeMeasureBound (hS : S.Valid d) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (S.measure.restrict (P.physical : Set ℂ)).map P.chart.symm ≤ C • μStrip := by
  obtain ⟨C,hC,hμ⟩ := exists_polygonCompact_measureUpper hS P.isCompact_physicalClosure
    (P.physicalClosure_subset_surface d) P.physical.isOpen.measurableSet P.physical_subset_closure
  refine ⟨C,hC,?_⟩
  calc
    _ ≤ (C • (volume : Measure ℂ).restrict (P.physical : Set ℂ)).map P.chart.symm :=
      Measure.map_mono hμ P.chart.symm.continuous.measurable
    _ = C • (μStrip).restrict P.model := by
      rw [Measure.map_smul, P.chart_symm_measurePreserving_model.map_eq]
      exact P.chart.symm.continuous.measurable.aemeasurable
    _ ≤ C • μStrip := by
      intro A
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self A) _

/-- Insert an equation coefficient using the actual affine inverse, with
zero extension in the original weighted polygon measure. -/
theorem exists_writeLp (hS : S.Valid d) :
    ∃ L : Lp V p μStrip →L[ℝ] PolygonLp (V := V) S p, ∀ v,
      (L v : ℂ → V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator (fun z ↦ v (P.chart.symm z)) := by
  obtain ⟨C,hC,hμ⟩ := P.exists_writeMeasureBound hS
  exact exists_localLpPullback S.measure μStrip (P.physical : Set ℂ) P.physical.isOpen.measurableSet
    P.chart.symm P.chart.symm.continuous.measurable hC hμ

end InteriorPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
