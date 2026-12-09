module

public import JainFirst.NativeInterface.PolygonEndLpRestriction
public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Native.BlockF2FibreFieldBounds
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! Genuine cutoff restriction from the weighted polygon trace completion
into the native full-strip completion, with all three raw jet slots. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer V2
open JainFirst.Native.Slice.Block
  (stripFibreJetField stripFibreJetField_apply memLp_top_stripFibreJetField_of_bound)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)

variable (D : Perturbation (form := form) d) {S : SobolevData} {δ : ℝ}
  (i : Fin (n+1))

/-- The nonnegative length toward the puncture, along the chosen half-strip. -/
@[expose] def signedEndLength (q : Point) : ℝ := if i = 0 then -q.1 else q.1

theorem continuous_signedEndLength : Continuous (signedEndLength i) := by
  by_cases hi : i = 0
  · convert (continuous_fst : Continuous (Prod.fst : Point → ℝ)).neg using 1
    funext q
    simp [signedEndLength,hi]
  · convert (continuous_fst : Continuous (Prod.fst : Point → ℝ)) using 1
    funext q
    simp [signedEndLength,hi]

theorem mem_endHalfStrip_iff_signedEndLength {q : Point} :
    q ∈ endHalfStrip (decide (i=0)) ↔ 0 ≤ signedEndLength i q ∧ q ∈ closedStrip := by
  by_cases hi : i = 0 <;> simp [signedEndLength,hi,endHalfStrip,closedStrip]

theorem mem_endInterior_iff_signedEndLength {q : Point} :
    q ∈ endInterior i ↔ 0 < signedEndLength i q ∧ q ∈ openStrip := by
  rw [mem_endInterior_iff]
  by_cases hi : i = 0 <;> simp [signedEndLength,hi,openStrip]

local notation "a" => (D.endChart i)
local notation "T" => endHalfStrip (decide (i=0))

private def cutoffSection (A : Point → V →L[ℝ] W) (ξ : ℂ → V) : Point → W :=
  (T).indicator (fun q ↦ A q (ξ ((a).toFun q)))

private theorem cutoffSection_zero (A : Point → V →L[ℝ] W) (ξ : ℂ → V)
    {R : ℝ} (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0)
    {q : Point} (hq : signedEndLength i q ≤ R) : cutoffSection D i A ξ q = 0 := by
  by_cases h : q ∈ (T)
  · rw [cutoffSection,indicator_of_mem h,hZero q ((mem_endHalfStrip_iff_signedEndLength i).1 h).2 hq]
    exact zero_apply _
  · exact indicator_of_notMem h _

private theorem cutoffSection_contDiffOn (A : Point → V →L[ℝ] W) (ξ : ℂ → V)
    (hA : ContDiffOn ℝ ∞ A closedStrip) (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    {R : ℝ} (hR : 0 < R)
    (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0) :
    ContDiffOn ℝ ∞ (cutoffSection D i A ξ) closedStrip := by
  let U : Set Point := {q | 0 < signedEndLength i q}
  let N : Set Point := {q | signedEndLength i q < R}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_signedEndLength i)
  have hN : IsOpen N := isOpen_lt (continuous_signedEndLength i) continuous_const
  have hUT : closedStrip ∩ U ⊆ (T) :=
    fun q hq ↦ (mem_endHalfStrip_iff_signedEndLength i).2 ⟨(show 0 < signedEndLength i q from hq.2).le,hq.1⟩
  have hWithin : ContDiffOn ℝ ∞ (cutoffSection D i A ξ) (closedStrip ∩ U) := by
    apply ((hA.mono inter_subset_left).clm_apply ((hξ.comp (a).smooth (a).mapsTo_surface).mono hUT)).congr
    intro q hq
    exact indicator_of_mem (hUT hq) _
  have hZeroOn : ContDiffOn ℝ ∞ (cutoffSection D i A ξ) (closedStrip ∩ N) :=
    contDiffOn_const.congr fun q hq ↦ cutoffSection_zero D i A ξ hZero (show signedEndLength i q < R from hq.2).le
  intro q hq
  by_cases hqU : q ∈ U
  · exact (contDiffWithinAt_inter (hU.mem_nhds hqU)).mp (hWithin q ⟨hq,hqU⟩)
  · have hqN : q ∈ N := (le_of_not_gt hqU).trans_lt hR
    exact (contDiffWithinAt_inter (hN.mem_nhds hqN)).mp (hZeroOn q ⟨hq,hqN⟩)

private theorem eventually_endChart_avoids_compact {K : Set ℂ} (hK : IsCompact K)
    (hKd : K ⊆ d.surface) :
    ∃ B ≥ (0 : ℝ), ∀ q ∈ (T), B < |q.1| → (a).toFun q ∉ K := by
  have hp : d.puncture i ∉ K := fun h ↦ (hKd h).2 (mem_range_self i)
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hp)
  have hnear := Metric.tendstoUniformlyOn_iff.mp (a).tendsTo_puncture ε hε
  by_cases hi : i = 0
  · simp only [endFilter,decide_eq_true hi,ite_true] at hnear
    obtain ⟨s,hs⟩ := eventually_atBot.mp hnear
    refine ⟨|s|,abs_nonneg _,fun q hq hb ↦ ?_⟩
    have hq₀ : q.1 ≤ 0 := by simpa [endHalfStrip,hi] using hq.1
    have hqs : q.1 ≤ s := by
      have h₁ := neg_abs_le s
      rw [abs_of_nonpos hq₀] at hb
      linarith
    exact hBall (by simpa [Metric.mem_ball,dist_comm] using hs q.1 hqs q.2 hq.2)
  · simp [endFilter,hi] at hnear
    obtain ⟨s,hs⟩ := hnear
    refine ⟨|s|,abs_nonneg _,fun q hq hb ↦ ?_⟩
    have hq₀ : 0 ≤ q.1 := by simpa [endHalfStrip,hi] using hq.1
    have hqs : s ≤ q.1 := by
      have h₁ := le_abs_self s
      rw [abs_of_nonneg hq₀] at hb
      linarith
    exact hBall (by simpa [Metric.mem_ball,dist_comm] using hs q.1 hqs q.2 hq.2.1 hq.2.2)

private theorem cutoffSection_hasCompactSupport (A : Point → V →L[ℝ] W) (ξ : ℂ → V)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) (hξK : tsupport ξ ⊆ K) :
    HasCompactSupport (cutoffSection D i A ξ) := by
  obtain ⟨B,_,hB⟩ := eventually_endChart_avoids_compact D i hK hKd
  let K' := Icc (-B) B ×ˢ Icc (0 : ℝ) 1
  have hK' : IsCompact K' := isCompact_Icc.prod isCompact_Icc
  have hsupp : support (cutoffSection D i A ξ) ⊆ K' := by
    intro q hq
    have hqT : q ∈ (T) := by
      by_contra h
      exact hq (indicator_of_notMem h _)
    refine ⟨abs_le.mp (le_of_not_gt fun hgt ↦ ?_),hqT.2⟩
    have hz : ξ ((a).toFun q) = 0 := by
      by_contra hn
      exact hB q hqT hgt (hξK (subset_tsupport ξ hn))
    exact hq (by rw [cutoffSection,indicator_of_mem hqT,hz,map_zero])
  exact hK'.of_isClosed_subset isClosed_closure (closure_minimal hsupp hK'.isClosed)

private theorem actual_weightedJet_end (hC : CylindricalOnEnds D S δ) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {q : Point} (hq : q ∈ endInterior i) :
    weightedJet S d ξ ((a).toFun q) = stripJet δ (ξ ∘ (a).toFun) q := by
  have hq' : q ∈ interior (T) := hq
  have hIn := mem_interior_iff_mem_nhds.mp hq'
  have hStrip := mem_of_superset hIn (fun _ hw ↦ (mem_endHalfStrip_iff_signedEndLength i).1 hw |>.2)
  have hSurf := mem_of_superset (isOpen_ball.mem_nhds ((a).mapsTo_interior q hq'))
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hξAt := (hξ.differentiableOn (by simp)).differentiableAt hSurf
  have haAt := ((a).smooth.differentiableOn (by simp)).differentiableAt hIn
  have hDeriv := (hξAt.hasFDerivAt.comp q haAt.hasFDerivAt).fderiv
  obtain ⟨h₁,h₂,_,h₃⟩ := hC i q hq'
  rw [weightedJet,stripJet,h₁,h₂,h₃,fderivWithin_of_mem_nhds hSurf,
    fderivWithin_of_mem_nhds hStrip,hDeriv]
  rfl

private theorem cutoffSection_stripJet (hC : CylindricalOnEnds D S δ)
    (A : Point → V →L[ℝ] W) (hA : ContDiffOn ℝ ∞ A closedStrip)
    {R : ℝ} (hR : 0 < R) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0)
    (ξ : ℂ → V) (hξ : ContDiffOn ℝ ∞ ξ d.surface) {q : Point} (hq : q ∈ openStrip) :
    stripFibreJetField A q ((endInterior i).indicator (fun w ↦ weightedJet S d ξ ((a).toFun w)) q) =
      stripJet δ (cutoffSection D i A ξ) q := by
  have hStrip : closedStrip ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  by_cases hU : q ∈ endInterior i
  · have hEq : cutoffSection D i A ξ =ᶠ[𝓝 q] (fun r ↦ A r (ξ ((a).toFun r))) := by
      filter_upwards [isOpen_interior.mem_nhds hU] with r hr
      exact indicator_of_mem (interior_subset hr) _
    have hAd := (hA.differentiableOn (by simp)).differentiableAt hStrip
    have hξd := ((hξ.comp (a).smooth (a).mapsTo_surface).differentiableOn (by simp)).differentiableAt
      (mem_interior_iff_mem_nhds.mp hU)
    have hd := (hAd.hasFDerivAt.clm_apply hξd.hasFDerivAt).fderiv
    change fderiv ℝ (fun r ↦ A r (ξ ((a).toFun r))) q = _ at hd
    rw [indicator_of_mem hU,actual_weightedJet_end D i hC hξ hU]
    simp only [stripFibreJetField_apply,stripJet,fderivWithin_of_mem_nhds hStrip,
      hEq.eq_of_nhds,hEq.fderiv_eq,hd,Function.comp_apply,Prod.smul_mk,map_smul,add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,smul_add]
  · have hq₀ : signedEndLength i q ≤ 0 := le_of_not_gt
      (fun h ↦ hU ((mem_endInterior_iff_signedEndLength i).2 ⟨h,hq⟩))
    have hEq : cutoffSection D i A ξ =ᶠ[𝓝 q] (fun _ ↦ (0 : W)) := by
      filter_upwards [(isOpen_lt (continuous_signedEndLength i) continuous_const).mem_nhds
        (hq₀.trans_lt hR)] with r hr
      exact cutoffSection_zero D i A ξ hZero (le_of_lt hr)
    rw [indicator_of_notMem hU,map_zero,stripJet,fderivWithin_of_mem_nhds hStrip]
    simp [hEq.eq_of_nhds,hEq.fderiv_eq]
    rfl

variable (hS : S.Valid d) (hC : CylindricalOnEnds D S δ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

private def readEndJetAmbient (A : Point → V →L[ℝ] W)
    (hBound : MemLp (stripFibreJetField A) ∞ μ) :
    Lp (Jet V) p S.measure →L[ℝ] Lp (Jet W) p μ :=
  (Lp.operatorMultiplication p (hBound.toLp (stripFibreJetField A))).comp
    (readEndLp D hS hC i p)

private theorem readEndJetAmbient_ae (A : Point → V →L[ℝ] W)
    (hBound : MemLp (stripFibreJetField A) ∞ μ) (v : Lp (Jet V) p S.measure) :
    (readEndJetAmbient D i hS hC p A hBound v : Point → Jet W) =ᵐ[μ]
      fun q ↦ stripFibreJetField A q ((endInterior i).indicator (fun r ↦ v ((a).toFun r)) q) := by
  filter_upwards [Lp.operatorMultiplication_ae (hBound.toLp (stripFibreJetField A))
    (readEndLp D hS hC i p v),hBound.coeFn_toLp,readEndLp_ae D hS hC i p v] with q hq hA hV
  exact hq.trans (by rw [hA,hV])

variable (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)

private theorem readEndJetAmbient_mapsTo (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A closedStrip) (hBound : MemLp (stripFibreJetField A) ∞ μ)
    {R : ℝ} (hR : 0 < R) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (A (s,if b then 1 else 0)) (F (side b) ((a).toFun (s,if b then 1 else 0))) (Q b s)) :
    MapsTo (readEndJetAmbient D i hS hC p A hBound) (PolygonW1p S d F p) (StripW1p δ Q p) := by
  let L := readEndJetAmbient D i hS hC p A hBound
  let P := (StripW1p δ Q p).comap L.toLinearMap
  have hP : IsClosed (P : Set (Lp (Jet V) p S.measure)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  have hspan : Submodule.span ℝ (polygonCore S d F p) ≤ P := by
    apply Submodule.span_le.2
    rintro v ⟨ξ,hξ,⟨K,hK,hKd,hξK⟩,hξF,hξv⟩
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨cutoffSection D i A ξ, cutoffSection_contDiffOn D i A ξ hA hξ hR hZero,
      cutoffSection_hasCompactSupport D i A ξ hK hKd hξK,?_,?_⟩
    · have hh : ∀ b s, cutoffSection D i A ξ (s,if b then 1 else 0) ∈ Q b s := by
        intro b s
        by_cases hq : (s,if b then 1 else 0) ∈ (T)
        · rw [cutoffSection,indicator_of_mem hq]
          exact hPlane b s hq (hξF (side b) _ (hSide b s hq))
        · rw [cutoffSection,indicator_of_notMem hq]
          exact (Q b s).zero_mem
      exact fun s ↦ ⟨hh false s,hh true s⟩
    · let U := endInterior i
      have hmp := measurePreserving_endMeasurableMap D hS hC i
      have hRestrict : S.measure.restrict (endImage (a)) ≪ S.measure :=
        Measure.absolutelyContinuous_of_le Measure.restrict_le_self
      have hOn : (fun q ↦ v ((a).toFun q)) =ᵐ[(volume : Measure Point).restrict U]
          fun q ↦ weightedJet S d ξ ((a).toFun q) := by
        filter_upwards [hmp.quasiMeasurePreserving.tendsto_ae.eventually (hRestrict.ae_eq hξv),
          ae_restrict_mem (show IsOpen U from isOpen_interior).measurableSet] with q he hq
        rwa [endMeasurableMap_eq (a) hq] at he
      have hInd := ae_restrict_of_ae (s := openStrip) ((ae_eq_restrict_iff_indicator_ae_eq₀
        (show IsOpen U from isOpen_interior).measurableSet.nullMeasurableSet).mp hOn)
      change (L v : Point → Jet W) =ᵐ[μ] stripJet δ (cutoffSection D i A ξ)
      filter_upwards [readEndJetAmbient_ae D i hS hC p A hBound v,hInd,
        ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q hq hi hstrip
      rw [hq,hi,cutoffSection_stripJet D i hC A hA hR hZero ξ hξ hstrip]
  exact fun _ hv ↦ (Submodule.topologicalClosure_minimal _ hspan hP) hv

/-- Restriction by a smooth seam cutoff into the genuine weighted full strip.
The two actual polygon traces map into the indicated full-strip trace planes. -/
def readEndW1p (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A closedStrip)
    (bound : ℝ) (hBound : ∀ q ∈ openStrip, ‖A q‖ + ‖fderiv ℝ A q‖ ≤ bound)
    {R : ℝ} (hR : 0 < R) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (A (s,if b then 1 else 0)) (F (side b) ((a).toFun (s,if b then 1 else 0))) (Q b s)) :
    PolygonW1p S d F p →L[ℝ] StripW1p δ Q p :=
  let hLp := memLp_top_stripFibreJetField_of_bound A
    ((hA.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)) bound hBound
  let L := readEndJetAmbient D i hS hC p A hLp
  (L.comp (PolygonW1p S d F p).subtypeL).codRestrict _
    (fun v ↦ readEndJetAmbient_mapsTo D i hS hC p F Q A hA hLp hR hZero side hSide hPlane v.property)

/-- The original weighted value and both original derivative slots appear
with the exact product rule on the same signed strip, and zero elsewhere. -/
theorem readEndW1p_ae (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ A closedStrip)
    (bound : ℝ) (hBound : ∀ q ∈ openStrip, ‖A q‖ + ‖fderiv ℝ A q‖ ≤ bound)
    {R : ℝ} (hR : 0 < R) (hZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ R → A q = 0)
    (side : Bool → Fin (n+1))
    (hSide : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      (a).toFun (s,if b then 1 else 0) ∈ d.side (side b))
    (hPlane : ∀ b s, (s,if b then 1 else 0) ∈ (T) →
      MapsTo (A (s,if b then 1 else 0)) (F (side b) ((a).toFun (s,if b then 1 else 0))) (Q b s))
    (v : PolygonW1p S d F p) :
    ((readEndW1p D i hS hC p F Q A hA bound hBound hR hZero side hSide hPlane v).val : Point → Jet W)
      =ᵐ[μ] (endInterior i).indicator (fun q ↦
        let j := v.val ((a).toFun q)
        (A q j.1,A q j.2.1 + fderiv ℝ A q (1,0) j.1,A q j.2.2 + fderiv ℝ A q (0,1) j.1)) := by
  let hLp := memLp_top_stripFibreJetField_of_bound A
    ((hA.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)) bound hBound
  filter_upwards [readEndJetAmbient_ae D i hS hC p A hLp v.val] with q hq
  change readEndJetAmbient D i hS hC p A hLp v.val q = _
  rw [hq]
  by_cases hi : q ∈ endInterior i
  · rw [indicator_of_mem hi,indicator_of_mem hi,stripFibreJetField_apply]
  · rw [indicator_of_notMem hi,indicator_of_notMem hi,map_zero]

end JainFirst.NativeInterface.PolygonEndLocalization
