module

public import JainFirst.NativeInterface.PolygonBoundaryBodyLp
public import JainFirst.NativeInterface.PolygonCompactJetPullback
public import JainFirst.NativeInterface.PolygonEuclideanJet
public import JainFirst.Native.BlockF2FibreFieldBounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import all JainFirst.NativeInterface.PolygonBoundaryBodyLp
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.StripGluingWeak
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Exact bounded jet coefficients on the two sides of a compact Cayley chart. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2 V2.MarkedAffineSplice StripGluing.Sobolev
open JainFirst.Native.Slice.Block (stripFibreJetField stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)
local notation "EJet" V:max => (V × (ℂ →L[ℝ] V))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The product-rule coefficient in the actual closed strip, including the
within derivative at its lower edge. -/
def withinFibreJetField (A : Point → V →L[ℝ] W) (q : Point) : Jet V →L[ℝ] Jet W :=
  let value := ContinuousLinearMap.fst ℝ V (V × V)
  let ds := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let dt := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  ((A q).comp value).prod
    (((A q).comp ds + (fderivWithin ℝ A closedStrip q (1,0)).comp value).prod
      ((A q).comp dt + (fderivWithin ℝ A closedStrip q (0,1)).comp value))

theorem withinFibreJetField_apply (A : Point → V →L[ℝ] W) (q : Point) (v : Jet V) :
    withinFibreJetField A q v = (A q v.1,
      A q v.2.1 + fderivWithin ℝ A closedStrip q (1,0) v.1,
      A q v.2.2 + fderivWithin ℝ A closedStrip q (0,1) v.1) := by
  unfold withinFibreJetField
  rfl

theorem withinFibreJetField_eq_on_interior (A : Point → V →L[ℝ] W) {q : Point}
    (hq : q ∈ openStrip) : withinFibreJetField A q = stripFibreJetField A q := by
  rw [withinFibreJetField,stripFibreJetField,fderivWithin_of_mem_nhds (stripClosed_mem_nhds hq)]

private theorem contDiffOn_withinFibreJetField [FiniteDimensional ℝ V] {A : Point → V →L[ℝ] W}
    (hA : ContDiffOn ℝ ∞ A closedStrip) :
    ContDiffOn ℝ ∞ (withinFibreJetField A) closedStrip := by
  have hD := hA.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)
  apply contDiffOn_clm_apply.2
  intro v
  rw [show (fun q ↦ withinFibreJetField A q v) = _ from funext fun q ↦ withinFibreJetField_apply A q v]
  exact (hA.clm_apply contDiffOn_const).prodMk
    (((hA.clm_apply contDiffOn_const).add
      ((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).prodMk
      ((hA.clm_apply contDiffOn_const).add
      ((hD.clm_apply contDiffOn_const).clm_apply contDiffOn_const)))

private def sampledAxes (a b : ℂ) : EJet V →L[ℝ] Jet V :=
  let read := ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V)
  (ContinuousLinearMap.fst ℝ V (ℂ →L[ℝ] V)).prod
    (((ContinuousLinearMap.apply ℝ V a).comp read).prod ((ContinuousLinearMap.apply ℝ V b).comp read))

private theorem sampledAxes_apply (a b : ℂ) (v : EJet V) :
    sampledAxes a b v = (v.1,v.2 a,v.2 b) := rfl

private def weightedAxes (S : SobolevData) (z : ℂ) (D : ℂ →L[ℝ] Point) : Jet V →L[ℝ] Jet V :=
  S.weight z • (ContinuousLinearMap.fst ℝ V (V × V)).prod
    (((ContinuousLinearMap.apply ℝ V (D (S.first z))).comp (jetDerivativeL (V := V))).prod
      ((ContinuousLinearMap.apply ℝ V (D (S.second z))).comp (jetDerivativeL (V := V))))

private theorem weightedAxes_apply (S : SobolevData) (z : ℂ) (D : ℂ →L[ℝ] Point)
    (v : Jet V) : weightedAxes S z D v =
    S.weight z • (v.1,jetDerivativeL v (D (S.first z)),jetDerivativeL v (D (S.second z))) := rfl

variable {n : ℕ} {d : Domain n} {i : Fin (n+1)} (P : BoundaryPatch d i)

@[expose] def modelCompact : Set Point :=
  (P.realChart.symm '' closedBall (P.anchor : ℂ) P.radius) ∩ closedStrip

theorem isCompact_modelCompact : IsCompact P.modelCompact :=
  ((isCompact_closedBall _ _).image P.realChart.symm.continuous).inter_right
    (isClosed_Icc.preimage continuous_snd)

theorem modelSurface_subset_compact : P.modelSurface ⊆ P.modelCompact := by
  intro q hq
  refine ⟨⟨P.realChart q,?_,P.realChart.symm_apply_apply q⟩,hq.2⟩
  rw [P.realChart_apply]
  exact ball_subset_closedBall hq.1

private theorem chart_mapsTo_compactSurface : MapsTo P.chart P.modelCompact d.surface := by
  intro q hq
  apply P.surface_maps
  obtain ⟨w,hw,rfl⟩ := hq.1
  have he : P.halfPlaneCoord (P.realChart.symm w) = w := by
    rw [← P.realChart_apply,P.realChart.apply_symm_apply]
  refine ⟨by rw [he]; exact hw,?_⟩
  change 0 ≤ (P.halfPlaneCoord (P.realChart.symm w)).im
  rw [P.halfPlaneCoord_im]
  exact hq.2.1

private theorem inverse_mapsTo_closedStrip_compact :
    MapsTo P.inverse P.physicalCompact closedStrip := by
  rintro _ ⟨w,hw,rfl⟩
  have he : outputHalfPlaneCoordinate d (fromOutputHalfPlane d w) = w := fromOutputHalfPlane_right d hw.2
  have hi : (P.inverse (fromOutputHalfPlane d w)).2 = w.im := by
    rw [← P.halfPlaneCoord_im,P.halfPlaneCoord_inverse,he]
  have hn : ‖w - (P.anchor : ℂ)‖ ≤ P.radius := by
    simpa only [dist_eq_norm] using mem_closedBall.mp hw.1
  have h := Complex.abs_im_le_norm (w - (P.anchor : ℂ))
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h
  exact ⟨by rw [hi]; exact hw.2, by rw [hi]; exact ((abs_le.mp h).2.trans hn).trans P.radius_lt_one.le⟩

private theorem chart_and_derivative_contDiffOn :
    ContDiffOn ℝ ∞ P.chart P.modelCompact ∧
      ContDiffOn ℝ ∞ (fderiv ℝ P.chart) P.modelCompact := by
  let U : Set Point := {q | P.halfPlaneCoord q + Complex.I ≠ 0}
  have hU : IsOpen U := (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage
    (P.halfPlaneCoord_contDiff.continuous.add continuous_const)
  have hc : ContDiffOn ℝ ∞ P.chart U := fun q hq ↦
    ((contDiffAt_fromOutputHalfPlane_of_positive d P.positive hq).comp q
      P.halfPlaneCoord_contDiff.contDiffAt).contDiffWithinAt
  have hKU : P.modelCompact ⊆ U := by
    rintro q ⟨⟨w,hw,rfl⟩,_⟩
    change P.halfPlaneCoord (P.realChart.symm w) + Complex.I ≠ 0
    rw [← P.realChart_apply,P.realChart.apply_symm_apply]
    exact P.pole_avoided w hw
  exact ⟨hc.mono hKU,(hc.fderiv_of_isOpen hU (by simp)).mono hKU⟩

private theorem inverse_and_derivative_contDiffOn :
    ContDiffOn ℝ ∞ P.inverse P.physicalCompact ∧
      ContDiffOn ℝ ∞ (fderiv ℝ P.inverse) P.physicalCompact := by
  let b := (d.puncture 0)⁻¹
  let U : Set ℂ := {z | b*z ≠ 1}
  have hU : IsOpen U := (isOpen_ne : IsOpen {z : ℂ | z ≠ 1}).preimage
    (continuous_const.mul continuous_id)
  have hKU : P.physicalCompact ⊆ U := fun z hz ↦ invPoleAvoid (P.physicalCompact_subset_surface hz)
  have hc : ContDiffOn ℝ ∞ P.inverse U := by
    intro z hz
    have hψ : ContDiffAt ℝ ∞ (outputHalfPlaneCoordinate d) z := by
      rw [outputFormula]
      exact (contDiffAt_inverseCayley hz).comp z (contDiffAt_const.mul contDiffAt_id)
    exact (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
      (hψ.sub contDiffAt_const)).contDiffWithinAt
  exact ⟨hc.mono hKU,(hc.fderiv_of_isOpen hU (by simp)).mono hKU⟩

variable {S : SobolevData}

/-- The localized model read has the literal physical value and the two
Cayley tangent directions before the fibre product rule. -/
def readJetCoefficient (A : Point → V →L[ℝ] W) (q : Point) : Jet V →L[ℝ] Jet W :=
  (withinFibreJetField A q).comp ((sampledAxes
      (fderiv ℝ P.chart q (1,0)) (fderiv ℝ P.chart q (0,1))).comp
    (polygonEuclideanJetCoefficient S (P.chart q)))

theorem readJetCoefficient_apply (A : Point → V →L[ℝ] W) (q : Point) (v : Jet V) :
    P.readJetCoefficient (S := S) A q v =
      let j := polygonEuclideanJetCoefficient S (P.chart q) v
      withinFibreJetField A q
        (j.1,j.2 (fderiv ℝ P.chart q (1,0)),j.2 (fderiv ℝ P.chart q (0,1))) := by
  unfold readJetCoefficient sampledAxes
  rfl

/-- The reverse coefficient restores the original source-frame vectors and
the actual polygon weight. -/
def writeJetCoefficient (B : Point → W →L[ℝ] V) (z : ℂ) : Jet W →L[ℝ] Jet V :=
  (weightedAxes S z (fderiv ℝ P.inverse z)).comp (withinFibreJetField B (P.inverse z))

theorem writeJetCoefficient_apply (B : Point → W →L[ℝ] V) (z : ℂ) (v : Jet W) :
    P.writeJetCoefficient (S := S) B z v =
      let j := withinFibreJetField B (P.inverse z) v
      S.weight z • (j.1,
        jetDerivativeL j (fderiv ℝ P.inverse z (S.first z)),
        jetDerivativeL j (fderiv ℝ P.inverse z (S.second z))) := by
  unfold writeJetCoefficient weightedAxes
  rfl

theorem readJetCoefficient_memLp [FiniteDimensional ℝ V] (hS : S.Valid d)
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip) :
    MemLp (P.modelInterior.indicator (P.readJetCoefficient (S := S) A)) ∞ μ := by
  apply memLp_top_indicator_of_compact_continuousOn P.isCompact_modelCompact
    P.isOpen_modelInterior.measurableSet
    (P.modelInterior_subset_surface.trans P.modelSurface_subset_compact)
  obtain ⟨he,hDe⟩ := P.chart_and_derivative_contDiffOn
  have hE := (contDiffOn_polygonEuclideanJetCoefficient (V := V) hS).comp he
    P.chart_mapsTo_compactSurface
  have hAxes : ContDiffOn ℝ ∞ (fun q ↦ sampledAxes (V := V)
      (fderiv ℝ P.chart q (1,0)) (fderiv ℝ P.chart q (0,1))) P.modelCompact := by
    apply contDiffOn_clm_apply.2
    intro j
    simp only [sampledAxes_apply]
    exact contDiffOn_const.prodMk ((j.2.contDiff.comp_contDiffOn
      (hDe.clm_apply contDiffOn_const)).prodMk (j.2.contDiff.comp_contDiffOn
      (hDe.clm_apply contDiffOn_const)))
  exact (((contDiffOn_withinFibreJetField hA).mono inter_subset_right).clm_comp
    (hAxes.clm_comp hE)).continuousOn

theorem writeJetCoefficient_memLp [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hS : S.Valid d)
    (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip) :
    MemLp (P.physicalInterior.indicator (P.writeJetCoefficient (S := S) B)) ∞ S.measure := by
  have hSub : P.physicalInterior ⊆ P.physicalCompact := fun z hz ↦ P.physicalWindow_surface_subset_compact
    ⟨hz.1,DiscBoundaryExpansion.openDisc_subset_surface d hz.2⟩
  apply memLp_top_indicator_of_compact_continuousOn P.isCompact_physicalCompact
    P.isOpen_physicalInterior.measurableSet hSub
  obtain ⟨he,hDe⟩ := P.inverse_and_derivative_contDiffOn
  have hAxes : ContDiffOn ℝ ∞ (fun z ↦ weightedAxes (V := V) S z
      (fderiv ℝ P.inverse z)) P.physicalCompact := by
    apply contDiffOn_clm_apply.2
    intro j
    simp only [weightedAxes_apply]
    exact (hS.2.2.1.mono P.physicalCompact_subset_surface).fun_smul
      (contDiffOn_const.prodMk (((jetDerivativeL j).contDiff.comp_contDiffOn
        (hDe.clm_apply (hS.1.mono P.physicalCompact_subset_surface))).prodMk
        ((jetDerivativeL j).contDiff.comp_contDiffOn
          (hDe.clm_apply (hS.2.1.mono P.physicalCompact_subset_surface)))))
  exact (hAxes.clm_comp ((contDiffOn_withinFibreJetField hB).comp he
    P.inverse_mapsTo_closedStrip_compact)).continuousOn

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
