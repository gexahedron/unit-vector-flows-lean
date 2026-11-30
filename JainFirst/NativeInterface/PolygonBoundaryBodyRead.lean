module

public import JainFirst.NativeInterface.PolygonBoundaryBodyJets
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore

/-! Compact one-side restriction on the original weighted polygon completion. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {i : Fin (n+1)} (P : BoundaryPatch d i)
  (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
  (hSupp : tsupport A ⊆ P.modelWindow)

private def readSection (ξ : ℂ → V) (q : Point) : W := A q (ξ (P.chart q))

private theorem readSection_support (ξ : ℂ → V) : tsupport (P.readSection A ξ) ⊆ tsupport A := by
  apply closure_minimal _ isClosed_closure
  intro q hq
  apply subset_tsupport A
  intro h
  exact hq (by rw [readSection,h,zero_apply])

include hA hSupp in
private theorem readSection_smooth {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface) :
    ContDiffOn ℝ ∞ (P.readSection A ξ) closedStrip := by
  have hE : ContDiffOn ℝ ∞ P.chart P.modelSurface :=
    fun q hq ↦ (P.chart_contDiffAt hq.1).contDiffWithinAt
  have hOn : ContDiffOn ℝ ∞ (P.readSection A ξ) P.modelSurface :=
    (hA.mono inter_subset_right).clm_apply (hξ.comp hE P.chart_mapsTo_surface)
  intro q hq
  by_cases h : q ∈ P.modelWindow
  · exact (hOn q ⟨h,hq⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (P.isOpen_modelWindow.mem_nhds h)) self_mem_nhdsWithin)
  · have hts : q ∉ tsupport (P.readSection A ξ) :=
      fun hz ↦ h (hSupp (P.readSection_support A ξ hz))
    have hv : ContDiffAt ℝ ∞ (fun _ : Point ↦ (0 : W)) q := contDiffAt_const
    apply ContDiffAt.contDiffWithinAt (hv.congr_of_eventuallyEq ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hts] with z hz
    exact image_eq_zero_of_notMem_tsupport hz

include hSupp in
private theorem readSection_compact (ξ : ℂ → V) : HasCompactSupport (P.readSection A ξ) := by
  have hK := (isCompact_closedBall (P.anchor : ℂ) P.radius).image P.realChart.symm.continuous
  apply hK.of_isClosed_subset isClosed_closure
  intro q hq
  have hU := hSupp (P.readSection_support A ξ hq)
  refine ⟨P.realChart q,?_,P.realChart.symm_apply_apply q⟩
  rw [P.realChart_apply]
  exact ball_subset_closedBall hU

variable {S : SobolevData}

include hA hSupp in
private theorem readSection_rawJet (hS : S.Valid d) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {q : Point} (hq : q ∈ openStrip) :
    P.modelInterior.indicator (fun r ↦ P.readJetCoefficient (S := S) A r
      (weightedJet S d ξ (P.chart r))) q = stripJet 0 (P.readSection A ξ) q := by
  have hT : closedStrip ∈ 𝓝 q := stripClosed_mem_nhds hq
  by_cases hU : q ∈ P.modelInterior
  · have hz := (P.chart_mapsTo_interior hU).2
    have hzS := DiscBoundaryExpansion.openDisc_subset_surface d hz
    have hNb : d.surface ∈ 𝓝 (P.chart q) := mem_of_superset (isOpen_ball.mem_nhds hz)
      (DiscBoundaryExpansion.openDisc_subset_surface d)
    have hx := ((hξ _ hzS).contDiffAt hNb).differentiableAt (by simp)
    have hE := ((P.chart_contDiffAt hU.1).differentiableAt (by simp)).hasFDerivAt
    have hC := hx.hasFDerivAt.comp q hE
    have hAx := ((hA q (mem_of_mem_nhds hT)).contDiffAt hT).differentiableAt (by simp)
    have hd : fderiv ℝ (P.readSection A ξ) q =
        (A q).comp ((fderiv ℝ ξ (P.chart q)).comp (fderiv ℝ P.chart q)) +
          (fderiv ℝ A q).flip (ξ (P.chart q)) :=
      (hAx.hasFDerivAt.clm_apply hC).fderiv
    rw [indicator_of_mem hU,P.readJetCoefficient_apply,polygonEuclideanJetCoefficient_weightedJet hS ξ hzS,
      fderivWithin_of_mem_nhds hNb,withinFibreJetField_apply,stripJet,
      fderivWithin_of_mem_nhds hT,fderivWithin_of_mem_nhds hT,hd]
    simp only [zero_mul,Real.exp_zero,one_smul,readSection,add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  · have hts : q ∉ tsupport (P.readSection A ξ) :=
      fun hz ↦ hU ⟨hSupp (P.readSection_support A ξ hz),hq⟩
    rw [indicator_of_notMem hU,stripJet,fderivWithin_of_mem_nhds hT,
      image_eq_zero_of_notMem_tsupport hts,fderiv_of_notMem_tsupport ℝ hts]
    simp only [zero_mul,Real.exp_zero,one_smul,zero_apply]
    rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [FiniteDimensional ℝ V]

include hA hSupp in
/-- The actual boundary read retains the lower moving trace through the
given fibre map. Its support is disjoint from the unused upper strip edge. -/
theorem exists_readW1p (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hPlane : ∀ s, (s,0) ∈ P.modelWindow →
      MapsTo (A (s,0)) (F i (P.chart (s,0))) (Q false s)) :
    ∃ R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p, ∀ x,
      ((R x).val : Point → Jet W) =ᵐ[μ]
        P.modelInterior.indicator (fun q ↦ P.readJetCoefficient (S := S) A q (x.val (P.chart q))) := by
  obtain ⟨c,hc,hμ⟩ := P.exists_readMeasureBound hS
  obtain ⟨L,hL⟩ := exists_localLpCoefficientPullback (p := p)
    μ S.measure P.modelInterior P.isOpen_modelInterior.measurableSet P.chart P.chart_measurable
    hc hμ (P.readJetCoefficient (S := S) A) (P.readJetCoefficient_memLp hS A hA)
  have hQMP : QuasiMeasurePreserving P.chart ((μ).restrict P.modelInterior) S.measure :=
    ⟨P.chart_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hμ⟩
  have hCore : MapsTo L (polygonCore S d F p) (stripCore 0 Q p) := by
    rintro v ⟨ξ,hξ,_,hF,hv⟩
    refine ⟨P.readSection A ξ,P.readSection_smooth A hA hSupp hξ,
      P.readSection_compact A hSupp ξ,?_,?_⟩
    · have hOff (q : Point) (hn : q ∉ P.modelWindow) : P.readSection A ξ q = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz ↦ hn (hSupp (P.readSection_support A ξ hz)))
      intro s
      constructor
      · by_cases h : (s,0) ∈ P.modelWindow
        · exact hPlane s h (hF i _ (P.chart_mapsTo_side h))
        · rw [hOff _ h]
          exact (Q false s).zero_mem
      · rw [hOff _ (P.upper_not_mem_modelWindow s)]
        exact (Q true s).zero_mem
    · have hEq : (fun q ↦ P.readJetCoefficient (S := S) A q (v (P.chart q))) =ᵐ[(μ).restrict P.modelInterior]
          fun q ↦ P.readJetCoefficient (S := S) A q (weightedJet S d ξ (P.chart q)) :=
        (hQMP.tendsto_ae.eventually hv).mono fun q h ↦ congrArg (P.readJetCoefficient (S := S) A q) h
      have hInd := (ae_eq_restrict_iff_indicator_ae_eq₀ P.isOpen_modelInterior.measurableSet.nullMeasurableSet).1 hEq
      filter_upwards [hL v,hInd,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with q hq he hs
      exact hq.trans (he.trans (P.readSection_rawJet A hA hSupp hS hξ hs))
  have hLmap : MapsTo L (PolygonW1p S d F p) (StripW1p 0 Q p) :=
    mapsTo_closedSpan_of_mapsTo_core L hCore
  let R := (L.comp (PolygonW1p S d F p).subtypeL).codRestrict (StripW1p 0 Q p)
    (fun x ↦ hLmap x.property)
  exact ⟨R,fun x ↦ hL x.val⟩

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
