module

public import JainFirst.NativeInterface.PolygonInteriorSobolevRead
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.StripGluingWeak
import all JainFirst.Floer.Polygon
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! Insertion from the original full-strip smooth core into the literal
weighted polygon completion on a compact interior chart. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch

open Floer V2 StripGluing.Sobolev
open JainFirst.Native.Slice.Block
  (stripFibreJetField stripFibreJetField_stripJet)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} {d : Domain n} {S : SobolevData}

/-- Recover the physical source-frame slots from the unweighted raw strip
jet through the actual affine inverse. -/
def weightedFromModel (S : SobolevData) (z : ℂ) : Jet V →L[ℝ] Jet V :=
  let val := ContinuousLinearMap.fst ℝ V (V × V)
  let sj := (ContinuousLinearMap.apply ℝ V (Complex.equivRealProdCLM (S.first z))).comp
    (jetDerivativeL (V := V))
  let tj := (ContinuousLinearMap.apply ℝ V (Complex.equivRealProdCLM (S.second z))).comp
    (jetDerivativeL (V := V))
  S.weight z • val.prod (sj.prod tj)

theorem weightedFromModel_apply (S : SobolevData) (z : ℂ) (v : Jet V) :
    weightedFromModel S z v = S.weight z • (v.1,
      jetDerivativeL v (Complex.equivRealProdCLM (S.first z)),
      jetDerivativeL v (Complex.equivRealProdCLM (S.second z))) := rfl

theorem continuousOn_weightedFromModel [FiniteDimensional ℝ V] (hS : S.Valid d) :
    ContinuousOn (weightedFromModel (V := V) S) d.surface := by
  have h : ContDiffOn ℝ ∞ (weightedFromModel (V := V) S) d.surface := by
    apply contDiffOn_clm_apply.2
    intro v
    have h₁ := (jetDerivativeL v).contDiff.comp_contDiffOn
      (Complex.equivRealProdCLM.contDiff.comp_contDiffOn hS.1)
    have h₂ := (jetDerivativeL v).contDiff.comp_contDiffOn
      (Complex.equivRealProdCLM.contDiff.comp_contDiffOn hS.2.1)
    simpa only [weightedFromModel_apply,Function.comp_apply] using
      hS.2.2.1.fun_smul (contDiffOn_const.prodMk (h₁.prodMk h₂))
  exact h.continuousOn

theorem jetDerivativeL_stripJet_zero (ξ : Point → V) {q : Point} (hq : closedStrip ∈ 𝓝 q) :
    jetDerivativeL (stripJet 0 ξ q) = fderiv ℝ ξ q := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [stripJet, fderivWithin_of_mem_nhds hq, zero_mul,Real.exp_zero,one_smul,
    jetDerivativeL_apply]
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_rhs => rw [hv,map_add,map_smul,map_smul]

variable (P : InteriorPatch)

private theorem memLp_top_window_weightedFromModel [FiniteDimensional ℝ V] (hS : S.Valid d) :
    MemLp ((P.physical : Set ℂ).indicator (weightedFromModel (V := V) S)) ∞ S.measure := by
  have hΩ : NullMeasurableSet (P.physical : Set ℂ) S.measure := P.physical.isOpen.measurableSet.nullMeasurableSet
  apply (memLp_indicator_iff_restrict (f := weightedFromModel (V := V) S)
    (p := (∞ : ℝ≥0∞)) hΩ).2
  have hC := continuousOn_weightedFromModel (V := V) hS
  obtain ⟨C,hC⟩ := P.isCompact_physicalClosure.exists_bound_of_continuousOn
    (hC.mono (P.physicalClosure_subset_surface d))
  have hMeas : AEStronglyMeasurable (weightedFromModel (V := V) S)
      (S.measure.restrict (P.physical : Set ℂ)) :=
    ((continuousOn_weightedFromModel (V := V) hS).mono
      (P.physical_subset_closure.trans (P.physicalClosure_subset_surface d))).aestronglyMeasurable
      P.physical.isOpen.measurableSet
  apply memLp_top_of_bound hMeas C
  filter_upwards [ae_restrict_mem P.physical.isOpen.measurableSet] with z hz
  exact hC z (P.physical_subset_closure hz)

private theorem inverse_mem_model {z : ℂ} (hz : z ∈ (P.physical : Set ℂ)) :
    P.chart.symm z ∈ P.model := by
  change P.chart (P.chart.symm z) ∈ (P.physical : Set ℂ)
  rwa [P.chart.apply_symm_apply]

variable (B : Point → W →L[ℝ] V) (hB : ContDiff ℝ ∞ B) (hSupp : tsupport B ⊆ P.model)

include hSupp in
private theorem insertGenerator_zero_off {ξ : Point → W}
    {z : ℂ} (hz : z ∉ (P.physical : Set ℂ)) :
    (fun w ↦ B (P.chart.symm w) (ξ (P.chart.symm w))) =ᶠ[𝓝 z] fun _ ↦ (0 : V) := by
  have hq : P.chart.symm z ∉ P.model := by
    intro h
    change P.chart (P.chart.symm z) ∈ (P.physical : Set ℂ) at h
    rw [P.chart.apply_symm_apply] at h
    exact hz h
  have h0 := eventuallyEq_zero_off_support (fun h ↦ hq (hSupp h))
  filter_upwards [P.chart.symm.continuous.continuousAt.eventually h0] with w hw
  change B (P.chart.symm w) = 0 at hw
  rw [hw, zero_apply]

include hB hSupp in
private theorem insertGenerator_smooth {ξ : Point → W}
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) :
    ContDiff ℝ ∞ (fun w ↦ B (P.chart.symm w) (ξ (P.chart.symm w))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ (P.physical : Set ℂ)
  · let q := P.chart.symm z
    have hq : q ∈ openStrip := P.model_subset_openStrip (P.inverse_mem_model hz)
    have hn : closedStrip ∈ 𝓝 q := continuous_snd.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hq.1 hq.2)
    exact (hB.contDiffAt.clm_apply ((hξ q (mem_of_mem_nhds hn)).contDiffAt hn)).comp z
      P.chart_symm_contDiff.contDiffAt
  · have h0 : ContDiffAt ℝ ∞ (fun _ : ℂ ↦ (0 : V)) z := contDiffAt_const
    exact h0.congr_of_eventuallyEq (insertGenerator_zero_off P B hSupp hz)

include hSupp in
private theorem insertGenerator_support (ξ : Point → W) :
    tsupport (fun w ↦ B (P.chart.symm w) (ξ (P.chart.symm w))) ⊆ P.physicalClosure := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have he := insertGenerator_zero_off P B hSupp (ξ := ξ) (fun h ↦ hn (P.physical_subset_closure h))
  exact hz he.self_of_nhds

include hB hSupp in
private theorem insertGenerator_weightedJet {ξ : Point → W} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : ℂ} (hz : z ∈ openDisc) :
    weightedJet S d (fun w ↦ B (P.chart.symm w) (ξ (P.chart.symm w))) z =
      (P.physical : Set ℂ).indicator (fun w ↦ weightedFromModel S w
        (stripFibreJetField B (P.chart.symm w) (stripJet 0 ξ (P.chart.symm w)))) z := by
  have hSurf : d.surface ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) (DiscBoundaryExpansion.openDisc_subset_surface d)
  by_cases hW : z ∈ (P.physical : Set ℂ)
  · let q := P.chart.symm z
    let η : Point → V := fun r ↦ B r (ξ r)
    have hq : q ∈ openStrip := P.model_subset_openStrip (P.inverse_mem_model hW)
    have hn : closedStrip ∈ 𝓝 q := continuous_snd.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds hq.1 hq.2)
    have hη : DifferentiableAt ℝ η q :=
      (hB.contDiffAt.clm_apply ((hξ q (mem_of_mem_nhds hn)).contDiffAt hn)).differentiableAt (by simp)
    have hd := (hη.hasFDerivAt.comp z (P.chart_symm_hasFDerivAt z)).fderiv
    rw [indicator_of_mem hW,stripFibreJetField_stripJet B hB.contDiffOn 0 hξ hq,
      weightedJet, fderivWithin_of_mem_nhds hSurf, weightedFromModel_apply]
    change S.weight z • (η q, fderiv ℝ (η ∘ P.chart.symm) z (S.first z),
      fderiv ℝ (η ∘ P.chart.symm) z (S.second z)) = _
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [jetDerivativeL_stripJet_zero η hn]
    simp only [stripJet,zero_mul,Real.exp_zero,one_smul]
    rfl
  · have he := insertGenerator_zero_off P B hSupp (ξ := ξ) hW
    have hd : fderiv ℝ (fun _ : ℂ ↦ (0 : V)) z = 0 := (hasFDerivAt_const _ z).fderiv
    rw [indicator_of_notMem hW, weightedJet, fderivWithin_of_mem_nhds hSurf]
    simp only [he.self_of_nhds,he.fderiv_eq,hd,zero_apply]
    exact smul_zero _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [FiniteDimensional ℝ V]

include hB hSupp in
/-- The actual compact interior insertion preserves the three weighted
polygon slots and vanishes on every original boundary arc. -/
theorem exists_writeW1p (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W) :
    ∃ R : StripW1p 0 Q p →L[ℝ] PolygonW1p S d F p, ∀ x,
      ((R x).val : ℂ → Jet V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator (fun z ↦
        weightedFromModel S z
          (stripFibreJetField B (P.chart.symm z) (x.val (P.chart.symm z)))) := by
  obtain ⟨L,hL⟩ := P.exists_writeLp (V := Jet V) (p := p) hS
  obtain ⟨c,hc,hμ⟩ := P.exists_writeMeasureBound hS
  have hQMP : QuasiMeasurePreserving P.chart.symm (S.measure.restrict (P.physical : Set ℂ)) μ :=
    ⟨P.chart.symm.continuous.measurable.aemeasurable,Measure.absolutelyContinuous_of_le_smul hμ⟩
  let hB' := memLp_top_localizedFibreJet P B hB hSupp
  let m := hB'.toLp (stripFibreJetField B)
  let M := Lp.operatorMultiplication p m
  let hweight := memLp_top_window_weightedFromModel (V := V) P hS
  let k := hweight.toLp ((P.physical : Set ℂ).indicator (weightedFromModel S))
  let C := (Lp.operatorMultiplication p k).comp (L.comp M)
  have hC (v : Lp (Jet W) p μ) :
      (C v : ℂ → Jet V) =ᵐ[S.measure] (P.physical : Set ℂ).indicator (fun z ↦
        weightedFromModel S z (stripFibreJetField B (P.chart.symm z) (v (P.chart.symm z)))) := by
    have hM : (M v : Point → Jet V) =ᵐ[μ] fun q ↦ stripFibreJetField B q (v q) := by
      filter_upwards [Lp.operatorMultiplication_ae m v,hB'.coeFn_toLp] with q hq hb
      exact hq.trans (by rw [hb])
    have hκ : (fun z ↦ M v (P.chart.symm z)) =ᵐ[S.measure.restrict (P.physical : Set ℂ)]
        fun z ↦ stripFibreJetField B (P.chart.symm z) (v (P.chart.symm z)) :=
      hQMP.tendsto_ae.eventually hM
    have hκ' := (ae_eq_restrict_iff_indicator_ae_eq₀ P.physical.isOpen.measurableSet.nullMeasurableSet).1 hκ
    filter_upwards [Lp.operatorMultiplication_ae k (L (M v)),hweight.coeFn_toLp,hL (M v),hκ'] with z hs hk hL hz
    change (Lp.operatorMultiplication p k (L (M v))) z = _
    rw [hs,hk,hL,hz]
    by_cases h : z ∈ (P.physical : Set ℂ)
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, zero_apply]
  let T := (PolygonW1p S d F p).comap C.toLinearMap
  have hT : IsClosed (T : Set (Lp (Jet W) p μ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage C.continuous
  have hspan : Submodule.span ℝ (stripCore 0 Q p) ≤ T := by
    apply Submodule.span_le.2
    rintro v ⟨ξ,hξ,_,_,hξv⟩
    let η := fun w ↦ B (P.chart.symm w) (ξ (P.chart.symm w))
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨η,(insertGenerator_smooth P B hB hSupp hξ).contDiffOn,
      ⟨P.physicalClosure,P.isCompact_physicalClosure,P.physicalClosure_subset_surface d,
        insertGenerator_support P B hSupp ξ⟩,?_,?_⟩
    · intro i z hz
      have hz' : z ∉ openDisc := by
        obtain ⟨t,_,rfl⟩ := hz
        simp [openDisc,Complex.norm_exp,Complex.mul_re]
      have he := insertGenerator_zero_off P B hSupp (ξ := ξ)
        (fun hz ↦ hz' (P.physical_subset_openDisc hz))
      change η z ∈ F i z
      rw [show η z = 0 from he.self_of_nhds]
      exact (F i z).zero_mem
    · have hν := hQMP.tendsto_ae.eventually hξv
      have hOn : (fun z ↦ weightedFromModel S z
          (stripFibreJetField B (P.chart.symm z) (v (P.chart.symm z))))
          =ᵐ[S.measure.restrict (P.physical : Set ℂ)]
          fun z ↦ weightedFromModel S z
            (stripFibreJetField B (P.chart.symm z) (stripJet 0 ξ (P.chart.symm z))) :=
        hν.mono fun z hz ↦ congrArg (fun j ↦ weightedFromModel S z
          (stripFibreJetField B (P.chart.symm z) j)) hz
      have hOn' := (ae_eq_restrict_iff_indicator_ae_eq₀ P.physical.isOpen.measurableSet.nullMeasurableSet).1 hOn
      have hOpen : ∀ᵐ z ∂S.measure, z ∈ openDisc := ae_restrict_mem isOpen_ball.measurableSet
      change (C v : ℂ → Jet V) =ᵐ[S.measure] weightedJet S d η
      filter_upwards [hC v,hOn',hOpen] with z hz hwin hopen
      exact hz.trans (hwin.trans (insertGenerator_weightedJet P B hB hSupp hξ hopen).symm)
  let R := (C.comp (StripW1p 0 Q p).subtypeL).codRestrict (PolygonW1p S d F p)
    (fun x ↦ (Submodule.topologicalClosure_minimal _ hspan hT) x.property)
  exact ⟨R,fun x ↦ hC x.val⟩

end JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch
