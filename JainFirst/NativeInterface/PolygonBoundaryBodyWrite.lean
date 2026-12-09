module

public import JainFirst.NativeInterface.PolygonBoundaryBodyJets
public import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import JainFirst.Floer.V4.Cards.NodesDomains
import JainFirst.NativeInterface.PolygonInteriorSobolevWrite
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.StripGluingWeak

/-! Insertion at a genuine boundary side of the weighted polygon. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch

open Floer V2 V2.MarkedAffineSplice StripGluing.Sobolev
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField_stripJet)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {i : Fin (n+1)} (P : BoundaryPatch d i)
  (B : Point → W →L[ℝ] V) (hB : ContDiffOn ℝ ∞ B closedStrip)
  (hSupp : tsupport B ⊆ P.modelWindow)

private def rawInsert (ξ : Point → W) (z : ℂ) : V := B (P.inverse z) (ξ (P.inverse z))

private def insertSection (ξ : Point → W) : ℂ → V := d.surface.indicator (P.rawInsert B ξ)

include hSupp in
private theorem rawInsert_zero_off (ξ : Point → W) {z : ℂ} (hz : z ∈ d.surface)
    (hW : z ∉ P.physicalWindow) : P.rawInsert B ξ =ᶠ[𝓝 z] fun _ ↦ (0 : V) := by
  have hN : P.inverse z ∉ tsupport B := by
    intro h
    have hw := hSupp h
    change P.halfPlaneCoord (P.inverse z) ∈ ball (P.anchor : ℂ) P.radius at hw
    rw [P.halfPlaneCoord_inverse] at hw
    exact hW hw
  have hOpen : IsOpen (tsupport B)ᶜ := isClosed_closure.isOpen_compl
  have hψ := (P.inverse_contDiffAt hz).continuousAt
  filter_upwards [hψ.preimage_mem_nhds (hOpen.mem_nhds (show P.inverse z ∈ (tsupport B)ᶜ from hN))]
    with y hy
  rw [rawInsert,image_eq_zero_of_notMem_tsupport hy,zero_apply]

include hSupp in
private theorem insertSection_zero_off (ξ : Point → W) {z : ℂ} (hz : z ∈ d.surface)
    (hW : z ∉ P.physicalWindow) : P.insertSection B ξ =ᶠ[𝓝 z] fun _ ↦ (0 : V) := by
  filter_upwards [P.rawInsert_zero_off B hSupp ξ hz hW] with y hy
  by_cases h : y ∈ d.surface
  · rw [insertSection,indicator_of_mem h]
    exact hy
  · exact indicator_of_notMem h _

include hB hSupp in
private theorem insertSection_smooth {ξ : Point → W} (hξ : ContDiffOn ℝ ∞ ξ closedStrip) :
    ContDiffOn ℝ ∞ (P.insertSection B ξ) d.surface := by
  have hψ : ContDiffOn ℝ ∞ P.inverse (P.physicalWindow ∩ d.surface) :=
    fun z hz ↦ (P.inverse_contDiffAt hz.2).contDiffWithinAt
  have hOn : ContDiffOn ℝ ∞ (P.rawInsert B ξ) (P.physicalWindow ∩ d.surface) :=
    (hB.clm_apply hξ).comp hψ (P.inverse_mapsTo_surface.mono_right inter_subset_right)
  have hRaw : ContDiffOn ℝ ∞ (P.rawInsert B ξ) d.surface := by
    intro z hz
    by_cases h : z ∈ P.physicalWindow
    · have hN : P.physicalWindow ∈ 𝓝 z :=
        (outputHalfPlaneCoordinate_contDiffAt d hz).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds h)
      exact (hOn z ⟨h,hz⟩).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds hN) self_mem_nhdsWithin)
    · have h0 : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ (0 : V)) z := contDiffAt_const
      exact (h0.congr_of_eventuallyEq (P.rawInsert_zero_off B hSupp ξ hz h)).contDiffWithinAt
  exact hRaw.congr fun _ hz ↦ indicator_of_mem hz _

include hSupp in
private theorem insertSection_support (ξ : Point → W) :
    tsupport (P.insertSection B ξ) ⊆ P.physicalCompact := by
  apply closure_minimal _ P.isCompact_physicalCompact.isClosed
  intro z hz
  have hs : z ∈ d.surface := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  have hw : z ∈ P.physicalWindow := by
    by_contra h
    exact hz (P.insertSection_zero_off B hSupp ξ hs h).self_of_nhds
  exact P.physicalWindow_surface_subset_compact ⟨hw,hs⟩

private theorem inverse_axis_of_side {j : Fin (n+1)} {z : ℂ} (hz : z ∈ d.side j) :
    (P.inverse z).2 = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt P.positive)
  have hm := mem_image_of_mem (outputHalfPlaneCoordinate d) hz
  rw [outputHalfPlane_image_side d j] at hm
  obtain ⟨r,hr,he⟩ := hm
  rw [← P.halfPlaneCoord_im,P.halfPlaneCoord_inverse,← he, ofReal_im]

include hSupp in
private theorem insertSection_boundary {ξ : Point → W}
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hQ : ∀ s, ξ (s,0) ∈ Q false s ∧ ξ (s,1) ∈ Q true s)
    (hPlane : ∀ s, (s,0) ∈ P.modelWindow →
      MapsTo (B (s,0)) (Q false s) (F i (P.chart (s,0)))) :
    ∀ j z, z ∈ d.side j → P.insertSection B ξ z ∈ F j z := by
  intro j z hz
  have hzS := d.side_subset_surface j hz
  by_cases hW : z ∈ P.physicalWindow
  · let s := (P.inverse z).1
    have hq : P.inverse z = (s,0) := Prod.ext rfl (P.inverse_axis_of_side hz)
    have hs : (s,0) ∈ P.modelWindow := by
      rw [← hq]
      exact (P.inverse_mapsTo_surface (show z ∈ P.physicalWindow ∩ d.surface from ⟨hW,hzS⟩)).1
    have hSide := P.chart_mapsTo_side hs
    rw [← hq,P.chart_inverse hzS] at hSide
    have he : j = i := by
      by_contra hn
      exact (disjoint_left.1 (DiscBoundaryExpansion.originalSides_separated d hn)) hz hSide
    subst j
    have hPlane' := hPlane s hs
    have hChart : P.chart (s,0) = z := by rw [← hq,P.chart_inverse hzS]
    rw [hChart] at hPlane'
    rw [insertSection,indicator_of_mem hzS,rawInsert,hq]
    exact hPlane' (hQ s).1
  · rw [(P.insertSection_zero_off B hSupp ξ hzS hW).self_of_nhds]
    exact (F j z).zero_mem

variable {S : SobolevData}

include hB hSupp in
private theorem insertSection_rawJet {ξ : Point → W}
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) {z : ℂ} (hz : z ∈ openDisc) :
    P.physicalInterior.indicator (fun y ↦ P.writeJetCoefficient (S := S) B y
      (stripJet 0 ξ (P.inverse y))) z =
        weightedJet S d (P.insertSection B ξ) z := by
  have hSub := DiscBoundaryExpansion.openDisc_subset_surface d
  have hS : d.surface ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hSub
  by_cases hW : z ∈ P.physicalInterior
  · let q := P.inverse z
    let η : Point → V := fun r ↦ B r (ξ r)
    have hq : q ∈ openStrip := (P.inverse_mapsTo_interior hW).2
    have hT := stripClosed_mem_nhds hq
    have hη : DifferentiableAt ℝ η (P.inverse z) :=
      ((hB.clm_apply hξ).contDiffAt hT).differentiableAt (by simp)
    have hψ := ((P.inverse_contDiffAt (hSub hz)).differentiableAt (by simp)).hasFDerivAt
    have hD : fderiv ℝ (P.rawInsert B ξ) z =
        (fderiv ℝ η q).comp (fderiv ℝ P.inverse z) := by
      rw [show P.rawInsert B ξ = η ∘ P.inverse from rfl]
      exact (hη.hasFDerivAt.comp z hψ).fderiv
    have hEq : P.insertSection B ξ =ᶠ[𝓝 z] P.rawInsert B ξ := by
      filter_upwards [hS] with y hy
      exact indicator_of_mem hy _
    rw [indicator_of_mem hW,P.writeJetCoefficient_apply,
      withinFibreJetField_eq_on_interior B hq,stripFibreJetField_stripJet B hB 0 hξ hq,
      weightedJet,fderivWithin_of_mem_nhds hS,hEq.fderiv_eq,hD,hEq.self_of_nhds]
    change S.weight z • ((stripJet 0 η q).1,
      jetDerivativeL (stripJet 0 η q) (fderiv ℝ P.inverse z (S.first z)),
      jetDerivativeL (stripJet 0 η q) (fderiv ℝ P.inverse z (S.second z))) = _
    rw [InteriorPatch.jetDerivativeL_stripJet_zero η hT]
    simp only [stripJet,zero_mul,Real.exp_zero,one_smul,
      ContinuousLinearMap.comp_apply,rawInsert,η,q]
  · have h := P.insertSection_zero_off B hSupp ξ (hSub hz) (fun h ↦ hW ⟨h,hz⟩)
    have hd : fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z = 0 := (hasFDerivAt_const _ z).fderiv
    rw [indicator_of_notMem hW,weightedJet,fderivWithin_of_mem_nhds hS]
    simp only [h.self_of_nhds,h.fderiv_eq,hd,zero_apply]
    exact (smul_zero _).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

include hB hSupp in
/-- The closed-strip completion inserts into the fixed weighted polygon
completion with its actual lower trace transported to the chosen side. -/
theorem exists_writeW1p (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hPlane : ∀ s, (s,0) ∈ P.modelWindow →
      MapsTo (B (s,0)) (Q false s) (F i (P.chart (s,0)))) :
    ∃ L : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p, ∀ x,
      ((L x).val : ℂ → Jet V) =ᵐ[S.measure]
        P.physicalInterior.indicator (fun z ↦ P.writeJetCoefficient (S := S) B z (x.val (P.inverse z))) := by
  obtain ⟨c,hc,hμ⟩ := P.exists_writeMeasureBound hS
  obtain ⟨L,hL⟩ := exists_localLpCoefficientPullback (p := p) S.measure μ P.physicalInterior
    P.isOpen_physicalInterior.measurableSet P.inverse P.inverse_measurable hc hμ
    (P.writeJetCoefficient (S := S) B) (P.writeJetCoefficient_memLp hS B hB)
  have hQMP : QuasiMeasurePreserving P.inverse (S.measure.restrict P.physicalInterior) μ :=
    ⟨P.inverse_measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hμ⟩
  have hCore : MapsTo L (stripCore 0 Q p) (polygonCore S d F p) := by
    rintro v ⟨ξ,hξ,_,hQ,hv⟩
    refine ⟨P.insertSection B ξ,P.insertSection_smooth B hB hSupp hξ,
      ⟨P.physicalCompact,P.isCompact_physicalCompact,P.physicalCompact_subset_surface,
        P.insertSection_support B hSupp ξ⟩,
      P.insertSection_boundary B hSupp F Q hQ hPlane,?_⟩
    have hEq : (fun z ↦ P.writeJetCoefficient (S := S) B z (v (P.inverse z)))
        =ᵐ[S.measure.restrict P.physicalInterior]
        fun z ↦ P.writeJetCoefficient (S := S) B z (stripJet 0 ξ (P.inverse z)) :=
      (hQMP.tendsto_ae.eventually hv).mono fun z h ↦ congrArg (P.writeJetCoefficient (S := S) B z) h
    have hInd := (ae_eq_restrict_iff_indicator_ae_eq₀ P.isOpen_physicalInterior.measurableSet.nullMeasurableSet).1 hEq
    have hOpen : ∀ᵐ z ∂S.measure, z ∈ openDisc := ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [hL v,hInd,hOpen] with z hz he ho
    exact hz.trans (he.trans (P.insertSection_rawJet B hB hSupp hξ ho))
  have hLmap : MapsTo L (StripW1p 0 Q p) (PolygonW1p S d F p) :=
    mapsTo_closedSpan_of_mapsTo_core L hCore
  let R := (L.comp (StripW1p 0 Q p).subtypeL).codRestrict (PolygonW1p S d F p)
    (fun x ↦ hLmap x.property)
  exact ⟨R,fun x ↦ hL x.val⟩

end JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch
