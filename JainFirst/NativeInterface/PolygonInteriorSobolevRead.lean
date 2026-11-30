module

public import JainFirst.NativeInterface.PolygonInteriorPatch
public import JainFirst.NativeInterface.PolygonWindowRawJet
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Strips

/-! The localized read map on the actual polygon and full-strip completions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch

open Floer V2
open JainFirst.Native.Slice.Block
  (stripFibreJetField stripFibreJetField_apply memLp_top_stripFibreJetField_of_bound)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Jet" V:max => (V × V × V)
local notation "EJet" V:max => (V × (ℂ →L[ℝ] V))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Unweighted physical derivatives on the two axes of the affine chart. -/
def modelAxes : EJet V →L[ℝ] Jet V :=
  let val := ContinuousLinearMap.fst ℝ V (ℂ →L[ℝ] V)
  let deriv := ContinuousLinearMap.snd ℝ V (ℂ →L[ℝ] V)
  val.prod (((ContinuousLinearMap.apply ℝ V (1 : ℂ)).comp deriv).prod
    ((ContinuousLinearMap.apply ℝ V Complex.I).comp deriv))

theorem modelAxes_apply (a : EJet V) : modelAxes a = (a.1, a.2 1, a.2 Complex.I) := rfl

/-- A cutoff-supported fibre coefficient vanishes with its first jet on
a neighbourhood of every point outside its support. -/
theorem eventuallyEq_zero_off_support {Z U : Type} [TopologicalSpace Z] [Zero U]
    {A : Z → U} {q : Z} (hq : q ∉ tsupport A) : A =ᶠ[𝓝 q] (fun _ ↦ 0) := by
  have hOpen : IsOpen (tsupport A)ᶜ := isClosed_closure.isOpen_compl
  filter_upwards [hOpen.mem_nhds (show q ∈ (tsupport A)ᶜ from hq)] with z hz
  by_contra hz'
  exact hz (subset_tsupport A hz')

variable (P : InteriorPatch) (A : Point → V →L[ℝ] W)
  (hA : ContDiff ℝ ∞ A) (hSupp : tsupport A ⊆ P.model)

theorem model_subset_compact :
    P.model ⊆ P.chart.symm '' P.physicalClosure := by
  intro q hq
  exact ⟨P.chart q, P.physical_subset_closure hq, P.chart.symm_apply_apply q⟩

include hA hSupp in
theorem memLp_top_localizedFibreJet :
    MemLp (stripFibreJetField A) ∞ μ := by
  let K := P.chart.symm '' P.physicalClosure
  have hK : IsCompact K := P.isCompact_physicalClosure.image P.chart.symm.continuous
  have hCont : Continuous (fun q ↦ ‖A q‖ + ‖fderiv ℝ A q‖) :=
    hA.continuous.norm.add (hA.continuous_fderiv (by simp)).norm
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hCont.continuousOn
  apply memLp_top_stripFibreJetField_of_bound A (hA.of_le (by simp)).contDiffOn (max 0 C)
  intro q _
  by_cases hq : q ∈ K
  · have hnonneg : 0 ≤ ‖A q‖ + ‖fderiv ℝ A q‖ := by positivity
    have h := hC q hq
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at h
    exact h.trans (le_max_right _ _)
  · have he := eventuallyEq_zero_off_support (fun h ↦ hq (P.model_subset_compact (hSupp h)))
    have hd : fderiv ℝ (fun _ : Point ↦ (0 : V →L[ℝ] W)) q = 0 := (hasFDerivAt_const _ q).fderiv
    rw [show A q = 0 from he.self_of_nhds,he.fderiv_eq,hd]
    simpa only [ContinuousLinearMap.opNorm_zero,zero_add] using le_max_left (0 : ℝ) C

variable {n : ℕ} {d : Domain n} {S : SobolevData}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem differentiableAt_on_physical {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {q : Point} (hq : q ∈ P.model) :
    DifferentiableAt ℝ ξ (P.chart q) := by
  have hz := P.physical_subset_openDisc hq
  have hsub := DiscBoundaryExpansion.openDisc_subset_surface d
  have hn : d.surface ∈ 𝓝 (P.chart q) := mem_of_superset (isOpen_ball.mem_nhds hz) hsub
  exact ((hξ _ (hsub hz)).contDiffAt hn).differentiableAt (by simp)

include hSupp in
private theorem readGenerator_zero_off (ξ : ℂ → V) {q : Point} (hq : q ∉ P.model) :
    (fun w ↦ A w (ξ (P.chart w))) =ᶠ[𝓝 q] fun _ ↦ (0 : W) := by
  have h0 := eventuallyEq_zero_off_support (fun h ↦ hq (hSupp h))
  filter_upwards [h0] with w hw
  change A w = 0 at hw
  rw [hw,zero_apply]

include hA hSupp in
private theorem readGenerator_smooth {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) :
    ContDiff ℝ ∞ (fun q ↦ A q (ξ (P.chart q))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q ∈ P.model
  · have hz := P.physical_subset_openDisc hq
    have hsub := DiscBoundaryExpansion.openDisc_subset_surface d
    have hn : d.surface ∈ 𝓝 (P.chart q) := mem_of_superset (isOpen_ball.mem_nhds hz) hsub
    exact hA.contDiffAt.clm_apply
      (((hξ _ (hsub hz)).contDiffAt hn).comp q P.chart_contDiff.contDiffAt)
  · have h0 : ContDiffAt ℝ ∞ (fun _ : Point ↦ (0 : W)) q := contDiffAt_const
    exact h0.congr_of_eventuallyEq (readGenerator_zero_off P A hSupp ξ hq)

include hSupp in
private theorem readGenerator_compact (ξ : ℂ → V) :
    HasCompactSupport (fun q ↦ A q (ξ (P.chart q))) := by
  have hK := P.isCompact_physicalClosure.image P.chart.symm.continuous
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro q hq
  apply P.model_subset_compact (hSupp (subset_tsupport A ?_))
  intro h0
  exact hq (by simp only [h0, zero_apply])

include hA hSupp in
private theorem readGenerator_stripJet {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    {q : Point} (hstrip : q ∈ Floer.openStrip) :
    stripJet 0 (fun r ↦ A r (ξ (P.chart r))) q =
      stripFibreJetField A q
        (P.model.indicator (fun r ↦ modelAxes (ξ (P.chart r), fderiv ℝ ξ (P.chart r))) q) := by
  have hclosed : Floer.closedStrip ∈ 𝓝 q := Icc_mem_nhds hstrip.1 hstrip.2
    |> continuous_snd.continuousAt.preimage_mem_nhds
  by_cases hq : q ∈ P.model
  · have hξd := differentiableAt_on_physical P hξ hq
    have hcomp := hξd.hasFDerivAt.comp q (P.chart_hasFDerivAt q)
    have hη := (hA.contDiffAt.differentiableAt (by simp)).hasFDerivAt.clm_apply hcomp
    have hd : fderiv ℝ (fun r ↦ A r (ξ (P.chart r))) q =
        (A q).comp ((fderiv ℝ ξ (P.chart q)).comp Complex.equivRealProdCLM.symm.toContinuousLinearMap) +
          (fderiv ℝ A q).flip (ξ (P.chart q)) := hη.fderiv
    rw [indicator_of_mem hq, stripJet, fderivWithin_of_mem_nhds hclosed, hd,
      stripFibreJetField_apply, modelAxes_apply]
    simp only [zero_mul, Real.exp_zero, one_smul, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have h₁ : Complex.equivRealProdCLM.symm (1, 0) = 1 := by simp [Complex.equivRealProdCLM_symm_apply]
    have h₂ : Complex.equivRealProdCLM.symm (0, 1) = Complex.I := by simp [Complex.equivRealProdCLM_symm_apply]
    simp [h₁,h₂]
  · have hη := readGenerator_zero_off P A hSupp ξ hq
    have hd : fderiv ℝ (fun _ : Point ↦ (0 : W)) q = 0 := (hasFDerivAt_const _ q).fderiv
    rw [indicator_of_notMem hq, map_zero, stripJet, fderivWithin_of_mem_nhds hclosed]
    simp only [hη.self_of_nhds,hη.fderiv_eq,hd,zero_apply,zero_mul,Real.exp_zero,one_smul]
    rfl

variable [FiniteDimensional ℝ V]

include hA hSupp in
/-- The actual compact interior read gives all three model jets. Both
model trace planes can be chosen freely because the cutoff is away from the edges. -/
theorem exists_readW1p (hS : S.Valid d)
    (F : Fin (n+1) → ℂ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W) :
    ∃ R : PolygonW1p S d F p →L[ℝ] StripW1p 0 Q p, ∀ x,
      ((R x).val : Point → Jet W) =ᵐ[μ] fun q ↦ stripFibreJetField A q
        (P.model.indicator (fun r ↦ modelAxes
          (polygonEuclideanJetCoefficient S (P.chart r) (x.val (P.chart r)))) q) := by
  let ν := volume.restrict (P.physical : Set ℂ)
  obtain ⟨J,hJ⟩ := exists_polygonWindowRawJet (V := V) (p := p) hS P.physical
    P.physical_subset_openDisc P.isCompact_physicalClosure (P.physicalClosure_subset_surface d)
    P.physical_subset_closure
  obtain ⟨L,hL⟩ := P.exists_readWindowLp (V := EJet V) (p := p)
  obtain ⟨c,hc,hν⟩ := exists_polygonCompact_measureLower hS P.isCompact_physicalClosure
    (P.physicalClosure_subset_surface d) P.physical_subset_closure P.physical_subset_openDisc
  have hAbs : ν ≪ S.measure := Measure.absolutelyContinuous_of_le_smul hν
  let hB := memLp_top_localizedFibreJet P A hA hSupp
  let m := hB.toLp (stripFibreJetField A)
  let E := (modelAxes (V := V)).compLpL p μ
  let C := (Lp.operatorMultiplication p m).comp (E.comp (L.comp J))
  have hPull (v : Lp (Jet V) p S.measure) :
      (L (J v) : Point → EJet V) =ᵐ[μ]
        P.model.indicator (fun r ↦ polygonEuclideanJetCoefficient S (P.chart r) (v (P.chart r))) := by
    have hOn := P.chart_measurePreserving_model.quasiMeasurePreserving.tendsto_ae.eventually (hJ v)
    exact (hL (J v)).trans ((ae_eq_restrict_iff_indicator_ae_eq₀
      P.isOpen_model.measurableSet.nullMeasurableSet).1 hOn)
  have hC (v : Lp (Jet V) p S.measure) :
      (C v : Point → Jet W) =ᵐ[μ] fun q ↦ stripFibreJetField A q
        (P.model.indicator (fun r ↦ modelAxes
          (polygonEuclideanJetCoefficient S (P.chart r) (v (P.chart r)))) q) := by
    filter_upwards [Lp.operatorMultiplication_ae m (E (L (J v))),
      (modelAxes (V := V)).coeFn_compLpL (L (J v)),hB.coeFn_toLp,hPull v] with q hm he hb hr
    change (Lp.operatorMultiplication p m (E (L (J v)))) q = _
    rw [hm, show m q = stripFibreJetField A q from hb, show E (L (J v)) q = _ from he, hr]
    by_cases hq : q ∈ P.model
    · simp only [indicator_of_mem hq]
    · simp only [indicator_of_notMem hq,map_zero]
  let T := (StripW1p 0 Q p).comap C.toLinearMap
  have hT : IsClosed (T : Set (Lp (Jet V) p S.measure)) :=
    (Submodule.isClosed_topologicalClosure _).preimage C.continuous
  have hspan : Submodule.span ℝ (polygonCore S d F p) ≤ T := by
    apply Submodule.span_le.2
    rintro v ⟨ξ,hξ,_,_,hξv⟩
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨fun q ↦ A q (ξ (P.chart q)), (readGenerator_smooth P A hA hSupp hξ).contDiffOn,
      readGenerator_compact P A hSupp ξ, ?_, ?_⟩
    · have hzero (q : Point) (hq : q ∉ Floer.openStrip) : A q (ξ (P.chart q)) = 0 := by
        have hn : q ∉ tsupport A := fun h ↦ hq (P.model_subset_openStrip (hSupp h))
        rw [(eventuallyEq_zero_off_support hn).self_of_nhds,zero_apply]
      intro s
      constructor
      · change A (s,0) (ξ (P.chart (s,0))) ∈ Q false s
        rw [hzero (s,0) (by simp [Floer.openStrip])]
        exact (Q false s).zero_mem
      · change A (s,1) (ξ (P.chart (s,1))) ∈ Q true s
        rw [hzero (s,1) (by simp [Floer.openStrip])]
        exact (Q true s).zero_mem
    · have hOn := P.chart_measurePreserving_model.quasiMeasurePreserving.tendsto_ae.eventually
        (hAbs.ae_eq hξv)
      have hWin : (fun q ↦ modelAxes (polygonEuclideanJetCoefficient S (P.chart q) (v (P.chart q))))
          =ᵐ[(μ).restrict P.model] fun q ↦ modelAxes (ξ (P.chart q),fderiv ℝ ξ (P.chart q)) := by
        filter_upwards [hOn, ae_restrict_mem P.isOpen_model.measurableSet] with q hq hqM
        have hz := P.physical_subset_openDisc hqM
        have hs := DiscBoundaryExpansion.openDisc_subset_surface d
        have hn : d.surface ∈ 𝓝 (P.chart q) := mem_of_superset (isOpen_ball.mem_nhds hz) hs
        rw [hq,polygonEuclideanJetCoefficient_weightedJet hS ξ (hs hz),fderivWithin_of_mem_nhds hn]
      have hWin' := (ae_eq_restrict_iff_indicator_ae_eq₀ P.isOpen_model.measurableSet.nullMeasurableSet).1 hWin
      change (C v : Point → Jet W) =ᵐ[μ] stripJet 0 (fun q ↦ A q (ξ (P.chart q)))
      filter_upwards [hC v,hWin',ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with q hq hwin hstrip
      exact hq.trans (by rw [hwin,readGenerator_stripJet P A hA hSupp hξ hstrip])
  let R := (C.comp (PolygonW1p S d F p).subtypeL).codRestrict (StripW1p 0 Q p)
    (fun x ↦ (Submodule.topologicalClosure_minimal _ hspan hT) x.property)
  exact ⟨R,fun x ↦ hC x.val⟩

end JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch
