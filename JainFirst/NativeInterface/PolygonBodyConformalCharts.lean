module

public import JainFirst.NativeInterface.PolygonInteriorPatch
public import JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.Native.BlockF2TraceBound

/-! The actual forward and inverse real differentials of the compact body
charts, with the holomorphic dilation factor retained. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer V2 V2.MarkedAffineSplice
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)

namespace InteriorPatch

variable (P : InteriorPatch)

theorem chart_fderiv_apply (q a : Point) :
    fderiv ℝ P.chart q a = Complex.equivRealProdCLM.symm a :=
  DFunLike.congr_fun (P.chart_hasFDerivAt q).fderiv a

theorem inverse_fderiv_apply (z a : ℂ) :
    fderiv ℝ P.chart.symm z a = Complex.equivRealProdCLM a :=
  DFunLike.congr_fun (P.chart_symm_hasFDerivAt z).fderiv a

end InteriorPatch

namespace BoundaryPatch

variable {n : ℕ} {d : Domain n} {i : Fin (n+1)} (P : BoundaryPatch d i)

def chartDilation (q : Point) : ℂ :=
  deriv (fromOutputHalfPlane d) (P.halfPlaneCoord q)

private theorem chart_fderiv_of_pole {q : Point}
    (hPole : P.halfPlaneCoord q + Complex.I ≠ 0) (a : Point) :
    fderiv ℝ P.chart q a = P.chartDilation q * Complex.equivRealProdCLM.symm a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt P.positive)
  have h : HasFDerivAt P.halfPlaneCoord Complex.equivRealProdCLM.symm.toContinuousLinearMap q :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.add_const _
  have hφ := (hasDerivAt_fromOutputHalfPlane d hPole).hasFDerivAt.restrictScalars ℝ
  rw [show P.chart = fromOutputHalfPlane d ∘ P.halfPlaneCoord from rfl,
    (hφ.comp q h).fderiv,ContinuousLinearMap.comp_apply,← hφ.fderiv,
    fderiv_fromOutputHalfPlane_apply d hPole]
  rfl

theorem chart_fderiv_apply {q : Point} (hq : q ∈ P.modelWindow) (a : Point) :
    fderiv ℝ P.chart q a = P.chartDilation q * Complex.equivRealProdCLM.symm a :=
  P.chart_fderiv_of_pole (P.pole_avoided _ (ball_subset_closedBall hq)) a

private theorem chartDilation_ne_zero_of_pole {q : Point}
    (hPole : P.halfPlaneCoord q + Complex.I ≠ 0) : P.chartDilation q ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt P.positive)
  exact fromOutputHalfPlane_deriv_ne_zero d hPole

theorem chartDilation_ne_zero {q : Point} (hq : q ∈ P.modelWindow) :
    P.chartDilation q ≠ 0 :=
  P.chartDilation_ne_zero_of_pole (P.pole_avoided _ (ball_subset_closedBall hq))

theorem chartDilation_ne_zero_on_compact {q : Point} (hq : q ∈ P.modelCompact) :
    P.chartDilation q ≠ 0 := by
  obtain ⟨w,hw,rfl⟩ := hq.1
  have hPole : P.halfPlaneCoord (P.realChart.symm w) + Complex.I ≠ 0 := by
    rw [← P.realChart_apply,P.realChart.apply_symm_apply]
    exact P.pole_avoided _ hw
  exact P.chartDilation_ne_zero_of_pole hPole

theorem chartDilation_contDiffOn : ContDiffOn ℝ ∞ P.chartDilation P.modelCompact := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ P.chart) P.modelCompact :=
    (P.chart_and_derivative_contDiffOn).2
  apply (h.clm_apply (contDiffOn_const (c := ((1,0) : Point)))).congr
  intro q hq
  obtain ⟨w,hw,rfl⟩ := hq.1
  have hPole : P.halfPlaneCoord (P.realChart.symm w) + Complex.I ≠ 0 := by
    rw [← P.realChart_apply,P.realChart.apply_symm_apply]
    exact P.pole_avoided _ hw
  have hOne : Complex.equivRealProdCLM.symm (1,0) = 1 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  simpa only [hOne,mul_one] using (P.chart_fderiv_of_pole hPole (1,0)).symm

/-- The actual inverse chart derivative includes the reciprocal complex
dilation, up to and including the lower strip edge. -/
theorem inverse_fderiv_apply {q : Point} (hq : q ∈ P.modelSurface) (a : ℂ) :
    fderiv ℝ P.inverse (P.chart q) a = Complex.equivRealProdCLM (a / P.chartDilation q) := by
  have hI := (P.inverse_contDiffAt (P.chart_mapsTo_surface hq)).differentiableAt (by simp)
  have hC := (P.chart_contDiffAt hq.1).differentiableAt (by simp)
  have h := hI.hasFDerivAt.comp q hC.hasFDerivAt
  have hEq : EqOn id (P.inverse ∘ P.chart) closedStrip :=
    fun r hr ↦ (P.inverse_chart hr.1).symm
  have hU := uniqueDiffOn_closedStrip q hq.2
  have he := (h.hasFDerivWithinAt.congr' hEq hq.2).fderivWithin hU
  rw [fderivWithin_id hU] at he
  have hDerivative := DFunLike.congr_fun he (Complex.equivRealProdCLM (a / P.chartDilation q))
  change Complex.equivRealProdCLM (a / P.chartDilation q) =
    fderiv ℝ P.inverse (P.chart q)
      (fderiv ℝ P.chart q (Complex.equivRealProdCLM (a / P.chartDilation q))) at hDerivative
  rw [P.chart_fderiv_apply hq.1,Complex.equivRealProdCLM.symm_apply_apply,
    ← mul_div_assoc,mul_comm (P.chartDilation q) a,
    mul_div_cancel_right₀ a (P.chartDilation_ne_zero hq.1)] at hDerivative
  exact hDerivative.symm

theorem inverse_mapsTo_modelCompact : MapsTo P.inverse P.physicalCompact P.modelCompact := by
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨⟨w,hw.1,?_⟩,P.inverse_mapsTo_closedStrip_compact ⟨w,hw,rfl⟩⟩
  have h : P.realChart (P.inverse (fromOutputHalfPlane d w)) = w := by
    rw [P.realChart_apply,P.halfPlaneCoord_inverse,fromOutputHalfPlane_right d hw.2]
  simpa only [P.realChart.symm_apply_apply] using (congrArg P.realChart.symm h).symm

end BoundaryPatch

end JainFirst.NativeInterface.PolygonBodyLocalization
