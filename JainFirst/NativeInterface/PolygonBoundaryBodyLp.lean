module

public import JainFirst.NativeInterface.PolygonBoundaryBodyPatch
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Function.Jacobian

/-! Both literal local (L^p) maps for the genuine boundary Cayley chart. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2 V2.MarkedAffineSplice V2.DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {n : ℕ} {d : Domain n} {i : Fin (n+1)} (P : BoundaryPatch d i)

def upperWindow : Set ℂ := ball (P.anchor : ℂ) P.radius ∩ {w : ℂ | 0 < w.im}

theorem isOpen_upperWindow : IsOpen P.upperWindow :=
  isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

def realChart : Point ≃ₜ ℂ :=
  (Homeomorph.addRight (P.anchor, 0)).trans Complex.equivRealProdCLM.symm.toHomeomorph

theorem realChart_apply (q : Point) : P.realChart q = P.halfPlaneCoord q := by
  change Complex.equivRealProdCLM.symm (q + (P.anchor,0)) = _
  rw [map_add,halfPlaneCoord]
  congr 1

theorem realChart_symm_apply (z : ℂ) :
    P.realChart.symm z = Complex.equivRealProdCLM (z - (P.anchor : ℂ)) := by
  apply P.realChart.injective
  rw [P.realChart.apply_symm_apply,P.realChart_apply,halfPlaneCoord,
    Complex.equivRealProdCLM.symm_apply_apply,sub_add_cancel]

theorem realChart_measurePreserving : MeasurePreserving P.realChart volume volume := by
  have h := MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod
  have hReal (a : ℝ) : MeasurePreserving (fun x : ℝ ↦ x + a) volume volume := by
    simpa only [add_comm a] using measurePreserving_add_left (volume : Measure ℝ) a
  have hb : MeasurePreserving (fun q : Point ↦ q + (P.anchor,0)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (hReal P.anchor).prod (hReal 0)
  exact h.comp hb

theorem realChart_preimage_upperWindow : P.realChart ⁻¹' P.upperWindow = P.modelInterior := by
  ext q
  change (P.realChart q ∈ ball (P.anchor : ℂ) P.radius ∧ 0 < (P.realChart q).im) ↔
    q ∈ P.modelWindow ∧ q.2 ∈ Ioo (0 : ℝ) 1
  rw [P.realChart_apply,P.halfPlaneCoord_im]
  constructor
  · rintro ⟨hb,hpos⟩
    have hm : ‖P.halfPlaneCoord q - (P.anchor : ℂ)‖ < P.radius := by
      rwa [mem_ball,dist_eq_norm] at hb
    have hq := Complex.abs_im_le_norm (P.halfPlaneCoord q - (P.anchor : ℂ))
    rw [sub_im,P.halfPlaneCoord_im,ofReal_im,sub_zero] at hq
    exact ⟨hb,hpos,(abs_le.mp hq).2.trans_lt (hm.trans P.radius_lt_one)⟩
  · rintro ⟨h,hq⟩
    exact ⟨h,hq.1⟩

theorem realChart_measurePreserving_model :
    MeasurePreserving P.realChart ((μ).restrict P.modelInterior) (volume.restrict P.upperWindow) := by
  rw [Measure.restrict_restrict_of_subset P.modelInterior_subset_strip,← P.realChart_preimage_upperWindow]
  exact P.realChart_measurePreserving.restrict_preimage_emb
    P.realChart.toMeasurableEquiv.measurableEmbedding P.upperWindow

theorem realChart_symm_measurePreserving_model :
    MeasurePreserving P.realChart.symm (volume.restrict P.upperWindow) ((μ).restrict P.modelInterior) :=
  MeasurePreserving.symm P.realChart.toMeasurableEquiv P.realChart_measurePreserving_model

private theorem measurable_halfPlaneForward (d : Domain n) : Measurable (fromOutputHalfPlane d) := by
  have h : fromOutputHalfPlane d = fun z : ℂ ↦ (d.puncture 0) * ((z - Complex.I) / (z + Complex.I)) :=
    funext fun z ↦ by rw [fromOutputHalfPlane,outputFrame_invFun_eq,cayley]
  rw [h]
  exact measurable_const.mul ((measurable_id.sub measurable_const).div (measurable_id.add measurable_const))

private theorem outputFormula (d : Domain n) :
    outputHalfPlaneCoordinate d = fun z ↦ inverseCayley ((d.puncture 0)⁻¹ * z) := by
  funext z
  rw [outputHalfPlaneCoordinate,outputFrame_toFun_eq]

private theorem measurable_halfPlaneInverse (d : Domain n) : Measurable (outputHalfPlaneCoordinate d) := by
  rw [outputFormula]
  have hm : Measurable (fun z : ℂ ↦ (d.puncture 0)⁻¹ * z) := measurable_const.mul measurable_id
  exact (measurable_const.mul (measurable_const.add hm)).div (measurable_const.sub hm)

theorem chart_measurable : Measurable P.chart :=
  (measurable_halfPlaneForward d).comp P.halfPlaneCoord_contDiff.continuous.measurable

theorem inverse_measurable : Measurable P.inverse :=
  Complex.equivRealProdCLM.continuous.measurable.comp
    ((measurable_halfPlaneInverse d).sub measurable_const)

private theorem upper_forward : MapsTo (fromOutputHalfPlane d) P.upperWindow P.physicalInterior := by
  intro w hw
  have hq : P.realChart.symm w ∈ P.modelInterior := by
    rw [← P.realChart_preimage_upperWindow]
    simpa only [mem_preimage,P.realChart.apply_symm_apply] using hw
  have h := P.chart_mapsTo_interior hq
  change fromOutputHalfPlane d (P.halfPlaneCoord (P.realChart.symm w)) ∈ P.physicalInterior at h
  rwa [← P.realChart_apply,P.realChart.apply_symm_apply] at h

private theorem physical_inverse : MapsTo (outputHalfPlaneCoordinate d) P.physicalInterior P.upperWindow := by
  intro z hz
  have hq := P.inverse_mapsTo_interior hz
  rw [← P.realChart_preimage_upperWindow] at hq
  change P.realChart (P.inverse z) ∈ P.upperWindow at hq
  rwa [P.realChart_apply,P.halfPlaneCoord_inverse] at hq

private theorem forwardJacobian (hn : 1 ≤ n) (w : ℂ) (hw : w + Complex.I ≠ 0) :
    (fderiv ℝ (fromOutputHalfPlane d) w).det ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact fderiv_fromOutputHalfPlane_det_ne_zero d hw

private theorem inverseCayley_hasDerivAt {w : ℂ} (hw : w ≠ 1) :
    HasDerivAt inverseCayley (2 * Complex.I / (1-w)^2) w := by
  have hN : HasDerivAt (fun z : ℂ ↦ Complex.I * (1+z)) Complex.I w := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id w).const_add 1).const_mul Complex.I)
  have hD : HasDerivAt (fun z : ℂ ↦ 1-z) (-1) w := by
    simpa only [id_eq] using ((hasDerivAt_id w).const_sub 1)
  have h := hN.div hD (show 1-w ≠ 0 from sub_ne_zero.mpr hw.symm)
  have he : (Complex.I * (1-w) - Complex.I * (1+w) * (-1)) / (1-w)^2 =
      2 * Complex.I / (1-w)^2 := by
    congr 1
    ring
  rw [he] at h
  exact h

private theorem inverseJacobian (z : ℂ) (hz : (d.puncture 0)⁻¹ * z ≠ 1) :
    (fderiv ℝ (outputHalfPlaneCoordinate d) z).det ≠ 0 := by
  let b := (d.puncture 0)⁻¹
  let a := (2 * Complex.I / (1-b*z)^2) * b
  have hb : b ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  have ha : a ≠ 0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 (sub_ne_zero.mpr hz.symm))) hb
  have hc : HasDerivAt (fun z : ℂ ↦ b*z) b z := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id z).const_mul b)
  have hψ : HasDerivAt (outputHalfPlaneCoordinate d) a z := by
    rw [outputFormula]
    exact (inverseCayley_hasDerivAt hz).comp z hc
  have hmul (v : ℂ) : fderiv ℝ (outputHalfPlaneCoordinate d) z v = a*v := by
    rw [(hψ.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul,mul_comm]
  intro he
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp he)
  apply LinearMap.ker_eq_bot.mpr
  intro v w hvw
  change fderiv ℝ (outputHalfPlaneCoordinate d) z v = fderiv ℝ (outputHalfPlaneCoordinate d) z w at hvw
  rw [hmul,hmul] at hvw
  exact mul_left_cancel₀ ha hvw

private theorem invPoleAvoid {z : ℂ} (hz : z ∈ d.surface) : (d.puncture 0)⁻¹ * z ≠ 1 := by
  intro he
  have hp : d.puncture 0 ≠ 0 := Complex.exp_ne_zero _
  have hh := congrArg (fun w : ℂ ↦ d.puncture 0 * w) he
  rw [← mul_assoc,mul_inv_cancel₀ hp,one_mul,mul_one] at hh
  exact hz.2 ⟨0,hh.symm⟩

private theorem forward_euclidean_bound :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (volume.restrict P.upperWindow).map (fromOutputHalfPlane d) ≤ C • volume.restrict P.physicalInterior := by
  let N : Set ℂ := {w | w + Complex.I ≠ 0}
  have ho : IsOpen N := (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage
    (continuous_id.add continuous_const)
  have hS : ContDiffOn ℝ 1 (fromOutputHalfPlane d) N := fun w hw ↦
    ((contDiffAt_fromOutputHalfPlane_of_positive d P.positive hw).of_le (by simp)).contDiffWithinAt
  have hK : closedBall (P.anchor : ℂ) P.radius ⊆ N := fun w hw ↦ P.pole_avoided w hw
  obtain ⟨c,L,hc,hlow,_⟩ := exists_det_bounds_of_isCompact ho hS
    (isCompact_closedBall _ _) hK (fun w hw ↦ forwardJacobian (d := d) P.positive w (hK hw))
  let C := (ENNReal.ofReal c)⁻¹
  refine ⟨C,ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne',?_⟩
  have hInj : InjOn (fromOutputHalfPlane d) P.upperWindow :=
    (show LeftInvOn (outputHalfPlaneCoordinate d) (fromOutputHalfPlane d) P.upperWindow from
      fun _ hw ↦ fromOutputHalfPlane_right d hw.2.le).injOn
  exact map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℂ)
    P.isOpen_upperWindow ((hS.differentiableOn one_ne_zero).mono
      (inter_subset_left.trans (ball_subset_closedBall.trans hK))) hInj P.upper_forward hc
    (fun w hw ↦ hlow w (ball_subset_closedBall hw.1))

private theorem inverse_euclidean_bound :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (volume.restrict P.physicalInterior).map (outputHalfPlaneCoordinate d) ≤ C • volume.restrict P.upperWindow := by
  let b := (d.puncture 0)⁻¹
  let N : Set ℂ := {z | b*z ≠ 1}
  have ho : IsOpen N := (isOpen_ne : IsOpen {z : ℂ | z ≠ 1}).preimage
    (continuous_const.mul continuous_id)
  have hS : ContDiffOn ℝ 1 (outputHalfPlaneCoordinate d) N := by
    intro z hz
    rw [outputFormula]
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ ↦ b*z) z := contDiffAt_const.mul contDiffAt_id
    exact (((contDiffAt_inverseCayley hz).comp z hc).of_le (by simp)).contDiffWithinAt
  have hK : P.physicalCompact ⊆ N := fun z hz ↦ invPoleAvoid (P.physicalCompact_subset_surface hz)
  obtain ⟨c,L,hc,hlow,_⟩ := exists_det_bounds_of_isCompact ho hS P.isCompact_physicalCompact hK
    (fun z hz ↦ inverseJacobian z (hK hz))
  let C := (ENNReal.ofReal c)⁻¹
  refine ⟨C,ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne',?_⟩
  have hSub : P.physicalInterior ⊆ P.physicalCompact := fun z hz ↦ P.physicalWindow_surface_subset_compact
    ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩
  have hInj : InjOn (outputHalfPlaneCoordinate d) P.physicalInterior :=
    (show LeftInvOn (fromOutputHalfPlane d) (outputHalfPlaneCoordinate d) P.physicalInterior from
      fun z hz ↦ fromOutputHalfPlane_left d (DiscBoundaryExpansion.openDisc_subset_surface d hz.2)).injOn
  exact map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure ℂ)
    P.isOpen_physicalInterior ((hS.differentiableOn one_ne_zero).mono (hSub.trans hK))
    hInj P.physical_inverse hc (fun z hz ↦ hlow z (hSub hz))

variable {S : SobolevData}

private theorem physicalInterior_subset_compact : P.physicalInterior ⊆ P.physicalCompact :=
  fun _ hz ↦ P.physicalWindow_surface_subset_compact ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩

theorem exists_readMeasureBound (hS : S.Valid d) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ((μ).restrict P.modelInterior).map P.chart ≤ C • S.measure := by
  obtain ⟨a,ha,hF⟩ := P.forward_euclidean_bound
  obtain ⟨b,hb,hSν⟩ := exists_polygonCompact_measureLower hS P.isCompact_physicalCompact
    P.physicalCompact_subset_surface P.physicalInterior_subset_compact inter_subset_right
  refine ⟨a*b,ENNReal.mul_ne_top ha hb,?_⟩
  have he : P.chart = fromOutputHalfPlane d ∘ P.realChart := by
    funext q
    rw [chart,Function.comp_apply,P.realChart_apply]
  rw [he,← Measure.map_map (measurable_halfPlaneForward d) P.realChart.continuous.measurable,
    P.realChart_measurePreserving_model.map_eq]
  apply hF.trans
  rw [mul_smul]
  intro U
  simp only [smul_apply,smul_eq_mul]
  exact mul_le_mul_right (hSν U) _

theorem exists_writeMeasureBound (hS : S.Valid d) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    (S.measure.restrict P.physicalInterior).map P.inverse ≤ C • μ := by
  obtain ⟨a,ha,hG⟩ := P.inverse_euclidean_bound
  obtain ⟨b,hb,hSν⟩ := exists_polygonCompact_measureUpper hS P.isCompact_physicalCompact
    P.physicalCompact_subset_surface P.isOpen_physicalInterior.measurableSet P.physicalInterior_subset_compact
  have he : P.inverse = P.realChart.symm ∘ outputHalfPlaneCoordinate d := by
    funext z
    rw [inverse,Function.comp_apply,P.realChart_symm_apply]
  refine ⟨b*a,ENNReal.mul_ne_top hb ha,?_⟩
  calc
    _ ≤ (b • volume.restrict P.physicalInterior).map P.inverse :=
      Measure.map_mono hSν P.inverse_measurable
    _ = b • ((volume.restrict P.physicalInterior).map (outputHalfPlaneCoordinate d)).map P.realChart.symm := by
      rw [Measure.map_smul b P.inverse_measurable.aemeasurable,he,
        Measure.map_map P.realChart.symm.continuous.measurable (measurable_halfPlaneInverse d)]
    _ ≤ b • ((a • volume.restrict P.upperWindow).map P.realChart.symm) := by
      intro U
      simp only [smul_apply,smul_eq_mul]
      exact mul_le_mul_right (Measure.map_mono hG P.realChart.symm.continuous.measurable U) _
    _ = (b*a) • (μ).restrict P.modelInterior := by
      rw [Measure.map_smul a P.realChart.symm.continuous.measurable.aemeasurable,
        P.realChart_symm_measurePreserving_model.map_eq,mul_smul]
    _ ≤ _ := by
      intro A
      simp only [smul_apply,smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self A) _

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem exists_readLp (hS : S.Valid d) : ∃ R : PolygonLp (V := V) S p →L[ℝ] Lp V p μ, ∀ v,
    (R v : Point → V) =ᵐ[μ] P.modelInterior.indicator (fun q ↦ v (P.chart q)) := by
  obtain ⟨C,hC,hM⟩ := P.exists_readMeasureBound hS
  exact exists_localLpPullback μ S.measure P.modelInterior P.isOpen_modelInterior.measurableSet
    P.chart P.chart_measurable hC hM

theorem exists_writeLp (hS : S.Valid d) : ∃ R : Lp V p μ →L[ℝ] PolygonLp (V := V) S p, ∀ v,
    (R v : ℂ → V) =ᵐ[S.measure] P.physicalInterior.indicator (fun z ↦ v (P.inverse z)) := by
  obtain ⟨C,hC,hM⟩ := P.exists_writeMeasureBound hS
  exact exists_localLpPullback S.measure μ P.physicalInterior P.isOpen_physicalInterior.measurableSet
    P.inverse P.inverse_measurable hC hM

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
