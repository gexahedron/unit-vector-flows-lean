module

public import JainFirst.NativeInterface.V2.DiscEndpoints
public import JainFirst.CapRawJetAlgebra
import all JainFirst.DiscSobolev
import all JainFirst.CapRawJetAlgebra
import all JainFirst.NativeInterface.V2.Decorated
import all TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import all TauCeti.Analysis.Sobolev.GraphStep.Basic

/-!
# Reading the native compact-disc completion in the weak Sobolev graph

The compact-disc norm records the value and the two Cartesian derivatives.
Its completed smooth jets therefore have a canonical bounded readout in the
weak first-derivative graph. This readout is injective, preserves the real
boundary condition, and intertwines the actual Cartesian Cauchy--Riemann
residual with the weak disc operator.

No density of smooth boundary-compatible fields in the weak graph is assumed.
In particular, surjectivity of this readout is a separate assertion.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open JainFirst.DiscSobolev JainFirst.CornerCap
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The native compact-disc measure is ordinary area on the open disc. -/
theorem compactDiscNorm_measure :
    surfaceMeasure compactDiscNorm Floer.openDisc = discMeasure := by
  simp [surfaceMeasure, compactDiscNorm, discMeasure, disc, Floer.openDisc]

private theorem compactDisc_measure_le :
    discMeasure ≤ (1 : ℝ≥0∞) • surfaceMeasure compactDiscNorm Floer.openDisc := by
  rw [compactDiscNorm_measure, one_smul]

/-- Read the native compact-disc target in the ordinary area-measure space. -/
def compactDiscLpRead {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F p (surfaceMeasure compactDiscNorm Floer.openDisc) →L[ℝ] DiscLp F p :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top compactDisc_measure_le

/-- The change of measure notation preserves the represented function. -/
theorem compactDiscLpRead_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Lp F p (surfaceMeasure compactDiscNorm Floer.openDisc)) :
    compactDiscLpRead u =ᵐ[discMeasure] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top compactDisc_measure_le u

private theorem compactDisc_measure_ge :
    surfaceMeasure compactDiscNorm Floer.openDisc ≤ (1 : ℝ≥0∞) • discMeasure := by
  rw [compactDiscNorm_measure, one_smul]

private def compactDiscLpWrite {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    DiscLp F p →L[ℝ] Lp F p (surfaceMeasure compactDiscNorm Floer.openDisc) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top compactDisc_measure_ge

private theorem compactDiscLpWrite_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : DiscLp F p) :
    compactDiscLpWrite u =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top compactDisc_measure_ge u

/-- The native and weak target conventions identify the same `Lp` element. -/
theorem compactDiscLpRead_injective {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Injective (compactDiscLpRead (F := F) (p := p)) := by
  intro u v huv
  apply Lp.ext
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  exact (compactDiscLpRead_ae u).symm.trans (huv ▸ compactDiscLpRead_ae v)

local notation "Raw" => Lp (E × E × E) p (surfaceMeasure compactDiscNorm Floer.openDisc)

private def compactDiscRawValue : Raw →L[ℝ] DiscLp E p :=
  ((ContinuousLinearMap.fst ℝ E (E × E)).compLpL p discMeasure).comp compactDiscLpRead

private def compactDiscRawDerivative : Raw →L[ℝ] DiscLp (ℂ →L[ℝ] E) p :=
  (((planarDerivativeL (V := E)).comp (ContinuousLinearMap.snd ℝ E (E × E))).compLpL
    p discMeasure).comp compactDiscLpRead

omit [CompleteSpace E] in
private theorem compactDiscRawValue_ae (u : Raw) :
    compactDiscRawValue u =ᵐ[discMeasure] fun z ↦ (u z).1 := by
  filter_upwards [(ContinuousLinearMap.fst ℝ E (E × E)).coeFn_compLpL
    (compactDiscLpRead u), compactDiscLpRead_ae u] with z hz hr
  change ((ContinuousLinearMap.fst ℝ E (E × E)).compLpL p discMeasure
    (compactDiscLpRead u)) z = _
  rw [hz, hr]
  rfl

omit [CompleteSpace E] in
private theorem compactDiscRawDerivative_ae (u : Raw) :
    compactDiscRawDerivative u =ᵐ[discMeasure] fun z ↦ planarDerivativeL (u z).2 := by
  filter_upwards [((planarDerivativeL (V := E)).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL
      (compactDiscLpRead u), compactDiscLpRead_ae u] with z hz hr
  change (((planarDerivativeL (V := E)).comp (ContinuousLinearMap.snd ℝ E (E × E))).compLpL
    p discMeasure (compactDiscLpRead u)) z = _
  rw [hz, hr]
  rfl

private def compactDiscRawGraph : Raw →L[ℝ]
    WeakDerivStepJetLp volume disc p (DiscLp E p) E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (compactDiscRawValue.prod compactDiscRawDerivative)

private def compactDiscWeakGraph : Submodule ℝ Raw :=
  (weakDerivStepSubmodule volume disc p (ContinuousLinearMap.id ℝ (DiscLp E p))).toSubmodule.comap
    compactDiscRawGraph.toLinearMap

private theorem compactDiscWeakGraph_closed : IsClosed (compactDiscWeakGraph (E := E) (p := p) : Set Raw) :=
  (weakDerivStepSubmodule volume disc p (ContinuousLinearMap.id ℝ (DiscLp E p))).isClosed.preimage
    (compactDiscRawGraph (E := E) (p := p)).continuous

private theorem mem_compactDiscWeakGraph (u : Raw) :
    u ∈ compactDiscWeakGraph ↔ HasWeakFDerivOn volume disc
      (compactDiscRawValue u) (compactDiscRawDerivative u) :=
  mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn (ContinuousLinearMap.id ℝ (DiscLp E p))
    (compactDiscRawGraph u)

variable (planes : ℂ → Submodule ℝ E)

/-- The literal compact-disc carrier required by endpoint acceptance. -/
abbrev CompactDiscW1p :=
  SurfaceW1p compactDiscNorm Floer.closedDisc Floer.openDisc
    (fun _ : Unit ↦ Floer.discBoundary) (fun _ ↦ planes) p

private theorem compactDiscW1p_le_weakGraph :
    CompactDiscW1p (p := p) planes ≤ compactDiscWeakGraph := by
  apply Submodule.topologicalClosure_minimal _ _ compactDiscWeakGraph_closed
  apply Submodule.span_le.2
  rintro a ⟨ξ, hξ, _, _, hraw⟩
  have hr : a =ᵐ[discMeasure] surfaceJet compactDiscNorm Floer.closedDisc ξ := by
    simpa only [compactDiscNorm_measure] using hraw
  have hv : compactDiscRawValue a =ᵐ[discMeasure] ξ := by
    filter_upwards [compactDiscRawValue_ae a, hr] with z hz hzr
    rw [hz, hzr]
    simp [surfaceJet, compactDiscNorm]
  have hd : compactDiscRawDerivative a =ᵐ[discMeasure] fderiv ℝ ξ := by
    filter_upwards [compactDiscRawDerivative_ae a, hr,
      ae_restrict_mem disc.isOpen.measurableSet] with z hz hzr hzd
    have hn : Floer.closedDisc ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall
    rw [hz, hzr]
    simp only [surfaceJet, compactDiscNorm, one_smul, fderivWithin_of_mem_nhds hn]
    exact planarDerivativeL_recover _
  apply (mem_compactDiscWeakGraph a).2
  exact (((hξ.of_le (by simp)).mono ball_subset_closedBall).hasWeakFDerivOn_fderiv
    (μ := volume) (Ω := disc)).congr_ae hv.symm |>.congr_ae_deriv hd.symm

/-- The completed native three-slot jet defines an actual weak Sobolev field. -/
def compactDiscWeakL : CompactDiscW1p (p := p) planes →L[ℝ] DiscW1p E p :=
  (compactDiscRawGraph.comp (CompactDiscW1p (p := p) planes).subtypeL).codRestrict _
    (fun u ↦ compactDiscW1p_le_weakGraph planes u.property)

/-- The weak value is the original value slot, without changing representatives. -/
theorem valueL_compactDiscWeakL_ae (u : CompactDiscW1p (p := p) planes) :
    valueL (compactDiscWeakL planes u) =ᵐ[discMeasure] fun z ↦ (u.val z).1 :=
  compactDiscRawValue_ae u.val

/-- The weak derivative is exactly reconstructed from the two original Cartesian slots. -/
theorem derivativeL_compactDiscWeakL_ae (u : CompactDiscW1p (p := p) planes) :
    derivativeL (compactDiscWeakL planes u) =ᵐ[discMeasure]
      fun z ↦ planarDerivativeL (u.val z).2 :=
  compactDiscRawDerivative_ae u.val

/-- Reading a completed compact-disc jet loses none of its three slots. -/
theorem compactDiscWeakL_injective : Injective (compactDiscWeakL (p := p) planes) := by
  intro u v huv
  have hv : (fun z ↦ (u.val z).1) =ᵐ[discMeasure] fun z ↦ (v.val z).1 :=
    (valueL_compactDiscWeakL_ae planes u).symm.trans
      ((congrArg valueL huv) ▸ valueL_compactDiscWeakL_ae planes v)
  have hd : (fun z ↦ planarDerivativeL (u.val z).2) =ᵐ[discMeasure]
      fun z ↦ planarDerivativeL (v.val z).2 :=
    (derivativeL_compactDiscWeakL_ae planes u).symm.trans
      ((congrArg derivativeL huv) ▸ derivativeL_compactDiscWeakL_ae planes v)
  apply Subtype.ext
  apply Lp.ext
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  filter_upwards [hv, hd] with z hz hzd
  apply Prod.ext hz
  exact Prod.ext (by simpa using DFunLike.congr_fun hzd 1)
    (by simpa using DFunLike.congr_fun hzd I)

private def compactDiscWeakJetL : DiscW1p E p →L[ℝ] DiscLp (E × E × E) p :=
  (((ContinuousLinearMap.inl ℝ E (E × E)).compLpL p discMeasure).comp valueL) +
    ((((ContinuousLinearMap.inr ℝ E (E × E)).comp
      ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).prod (ContinuousLinearMap.apply ℝ E I))).compLpL
        p discMeasure).comp derivativeL)

/-- Write the value and two Cartesian weak derivatives in the native raw
norm. Membership in the native smooth closure is not imposed here. -/
def compactDiscRawJetL : DiscW1p E p →L[ℝ] Raw :=
  compactDiscLpWrite.comp compactDiscWeakJetL

/-- The reverse writer preserves all three literal first-jet entries. -/
theorem compactDiscRawJetL_ae (u : DiscW1p E p) :
    compactDiscRawJetL u =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      fun z ↦ (valueL u z, derivativeL u z 1, derivativeL u z I) := by
  let A := ContinuousLinearMap.inl ℝ E (E × E)
  let B := (ContinuousLinearMap.inr ℝ E (E × E)).comp
    ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).prod (ContinuousLinearMap.apply ℝ E I))
  have h : compactDiscWeakJetL u =ᵐ[discMeasure]
      fun z ↦ (valueL u z, derivativeL u z 1, derivativeL u z I) := by
    filter_upwards [Lp.coeFn_add (A.compLpL p discMeasure (valueL u))
      (B.compLpL p discMeasure (derivativeL u)), A.coeFn_compLpL (valueL u),
      B.coeFn_compLpL (derivativeL u)] with z hz ha hb
    change (A.compLpL p discMeasure (valueL u) + B.compLpL p discMeasure (derivativeL u)) z = _
    rw [hz, Pi.add_apply, ha, hb]
    simp [A, B]
  exact (compactDiscLpWrite_ae (compactDiscWeakJetL u)).trans
    ((Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq h)

/-- Writing after reading a native completed jet recovers it exactly. -/
theorem compactDiscRawJetL_compactDiscWeakL (u : CompactDiscW1p (p := p) planes) :
    compactDiscRawJetL (compactDiscWeakL planes u) = u.val := by
  apply Lp.ext
  apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
  have hw := (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
    (compactDiscRawJetL_ae (compactDiscWeakL planes u))
  filter_upwards [hw, valueL_compactDiscWeakL_ae planes u,
    derivativeL_compactDiscWeakL_ae planes u] with z hz hv hd
  rw [hz, hv, hd, planarDerivativeL_one, planarDerivativeL_I]

/-- If the weak field's jet belongs to the native completion, reading it
recovers the original weak field. This is the exact remaining membership test. -/
theorem compactDiscWeakL_compactDiscRawJetL (u : DiscW1p E p)
    (hu : compactDiscRawJetL u ∈ CompactDiscW1p (p := p) planes) :
    compactDiscWeakL planes ⟨compactDiscRawJetL u, hu⟩ = u := by
  apply valueL_injective
  apply Lp.ext
  have hw := (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
    (compactDiscRawJetL_ae u)
  filter_upwards [valueL_compactDiscWeakL_ae planes ⟨compactDiscRawJetL u, hu⟩, hw]
    with z hz hwz
  exact hz.trans (congrArg Prod.fst hwz)

/-- The range consists exactly of the weak fields whose Cartesian jets
lie in the native closure of smooth boundary-compatible jets. -/
theorem mem_range_compactDiscWeakL_iff (u : DiscW1p E p) :
    u ∈ range (compactDiscWeakL (p := p) planes) ↔
      compactDiscRawJetL u ∈ CompactDiscW1p (p := p) planes := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [compactDiscRawJetL_compactDiscWeakL]
    exact v.property
  · intro hu
    exact ⟨⟨compactDiscRawJetL u, hu⟩, compactDiscWeakL_compactDiscRawJetL planes u hu⟩

/-- The native completion is a closed subspace of the weak graph with
equivalent inherited norms; no boundary-density theorem is needed. -/
theorem compactDiscWeakL_isClosedEmbedding :
    Topology.IsClosedEmbedding (compactDiscWeakL (p := p) planes) := by
  have hcomp : compactDiscRawJetL ∘ compactDiscWeakL (p := p) planes = Subtype.val :=
    funext (compactDiscRawJetL_compactDiscWeakL planes)
  have hi : Topology.IsInducing (compactDiscWeakL (p := p) planes) := by
    apply Topology.IsInducing.of_comp (compactDiscWeakL planes).continuous
      (compactDiscRawJetL (E := E) (p := p)).continuous
    rw [hcomp]
    exact Topology.IsEmbedding.subtypeVal.isInducing
  have hc : IsClosed (range (compactDiscWeakL (p := p) planes)) := by
    have he : range (compactDiscWeakL (p := p) planes) =
        compactDiscRawJetL ⁻¹' (CompactDiscW1p (p := p) planes : Set Raw) :=
      Set.ext (mem_range_compactDiscWeakL_iff planes)
    rw [he]
    exact (Submodule.isClosed_topologicalClosure _).preimage compactDiscRawJetL.continuous
  exact ⟨⟨hi, compactDiscWeakL_injective planes⟩, hc⟩

/-- Every weak field represented by a smooth boundary-compatible field
near the closed disc already belongs to the native completion. The compact
support required by the native definition is supplied by a cutoff. -/
theorem compactDiscRawJetL_mem_of_smooth_representative (u : DiscW1p E p)
    (ξ : ℂ → E) {U : Set ℂ} (hU : IsOpen U) (hdisc : Floer.closedDisc ⊆ U)
    (hξ : ContDiffOn ℝ ∞ ξ U)
    (hboundary : ∀ z ∈ Floer.discBoundary, ξ z ∈ planes z)
    (hvalue : valueL u =ᵐ[discMeasure] ξ) :
    compactDiscRawJetL u ∈ CompactDiscW1p (p := p) planes := by
  obtain ⟨η, hη, hcη, _, _, hηξ⟩ :=
    hξ.exists_contDiff_eventuallyEq_on_isCompact (isCompact_closedBall (0 : ℂ) 1) hU hdisc
  obtain ⟨v, hv, hd⟩ := exists_of_contDiff (p := p) (hη.of_le (by simp))
  have huv : u = v := by
    apply valueL_injective
    apply Lp.ext
    filter_upwards [hvalue, hv, ae_restrict_mem disc.isOpen.measurableSet] with z hu hv hz
    exact hu.trans ((hηξ z (ball_subset_closedBall hz)).self_of_nhds.symm.trans hv.symm)
  rw [huv]
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨η, hη.contDiffOn, hcη, ?_, ?_⟩
  · intro _ z hz
    rw [(hηξ z (sphere_subset_closedBall hz)).self_of_nhds]
    exact hboundary z hz
  · apply (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure)).ae_eq
    have hw := (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq
      (compactDiscRawJetL_ae v)
    filter_upwards [hw, hv, hd, ae_restrict_mem disc.isOpen.measurableSet] with z hz hv hd hzd
    have hn : Floer.closedDisc ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hzd) ball_subset_closedBall
    rw [hz, hv, hd]
    simp [surfaceJet, compactDiscNorm, fderivWithin_of_mem_nhds hn]

section Boundary

variable [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- A continuous represented native field is read pointwise on the entire
closed disc, including its boundary. -/
theorem representativeL_compactDiscWeakL_of_represented
    (u : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) (ξ : ℂ → E)
    (hξ : ContinuousOn ξ Floer.closedDisc)
    (hraw : (u.val : ℂ → E × E × E) =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
      surfaceJet compactDiscNorm Floer.closedDisc ξ)
    (z : closedBall (0 : ℂ) 1) :
    representativeL hq (compactDiscWeakL planes u) z = ξ z := by
  apply representativeL_eq_of_ae_eq hq _ hξ _ z
  have hr : (u.val : ℂ → E × E × E) =ᵐ[discMeasure]
      surfaceJet compactDiscNorm Floer.closedDisc ξ := by
    simpa only [compactDiscNorm_measure] using hraw
  filter_upwards [valueL_compactDiscWeakL_ae planes u, hr] with w hw hwr
  rw [hw, hwr]
  simp [surfaceJet, compactDiscNorm]

/-- The native smooth-jet completion retains the prescribed real
boundary planes in its continuous weak Sobolev trace. -/
theorem compactDiscWeakL_mem_boundarySubmodule
    (u : CompactDiscW1p (p := (q : ℝ≥0∞)) planes) :
    compactDiscWeakL planes u ∈ boundarySubmodule hq id (fun w : Circle ↦ planes w) := by
  let W := CompactDiscW1p (p := (q : ℝ≥0∞)) planes
  let R : Submodule ℝ W :=
    (boundarySubmodule hq id (fun w : Circle ↦ planes w)).comap
      (compactDiscWeakL planes).toLinearMap
  let T : Submodule ℝ (Lp (E × E × E) q (surfaceMeasure compactDiscNorm Floer.openDisc)) :=
    R.map W.subtype
  have hR : IsClosed (R : Set W) :=
    (isClosed_boundarySubmodule hq id (fun w : Circle ↦ planes w)).preimage
      (compactDiscWeakL planes).continuous
  have hW : IsClosed (W : Set (Lp (E × E × E) q
      (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    Submodule.isClosed_topologicalClosure _
  have hT : IsClosed (T : Set (Lp (E × E × E) q
      (surfaceMeasure compactDiscNorm Floer.openDisc))) :=
    hW.isClosedMap_subtype_val _ hR
  have hsub : W ≤ T := by
    apply Submodule.topologicalClosure_minimal _ _ hT
    apply Submodule.span_le.2
    rintro a ⟨ξ, hξ, hc, hb, hr⟩
    have ha : a ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hc, hb, hr⟩)
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    apply (mem_boundarySubmodule hq id _).2
    intro w
    change representativeL hq (compactDiscWeakL planes ⟨a, ha⟩) (circleInclusion w) ∈ planes (w : ℂ)
    exact (representativeL_compactDiscWeakL_of_represented planes hq ⟨a, ha⟩ ξ
      hξ.continuousOn hr (circleInclusion w)).symm ▸ hb () w w.property
  obtain ⟨v, hv, he⟩ := hsub u.property
  have hvu : v = u := Subtype.ext he
  exact hvu ▸ hv

/-- The native compact-disc space embeds continuously in the exact
weak graph with the same real boundary condition. -/
def compactDiscBoundaryWeakL : CompactDiscW1p (p := (q : ℝ≥0∞)) planes →L[ℝ]
    boundarySubmodule hq id (fun w : Circle ↦ planes w) :=
  (compactDiscWeakL planes).codRestrict _ (compactDiscWeakL_mem_boundarySubmodule planes hq)

theorem compactDiscBoundaryWeakL_injective :
    Injective (compactDiscBoundaryWeakL planes hq) := by
  intro u v huv
  exact compactDiscWeakL_injective planes (congrArg Subtype.val huv)

end Boundary

/-- The native Cartesian residual on the original raw compact-disc completion. -/
def compactDiscResidualL : CompactDiscW1p (p := p) planes →L[ℝ]
    Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc) :=
  ((((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) -
    I • ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))).compLpL
      p (surfaceMeasure compactDiscNorm Floer.openDisc)).comp
        (CompactDiscW1p (p := p) planes).subtypeL

/-- The normalized weak operator reads the original two derivative slots. -/
theorem dbarL_compactDiscWeakL_ae (u : CompactDiscW1p (p := p) planes) :
    dbarL (compactDiscWeakL planes u) =ᵐ[discMeasure]
      fun z ↦ (2 : ℂ)⁻¹ • ((u.val z).2.1 + I • (u.val z).2.2) := by
  filter_upwards [(conjWirtingerPartL (E := E)).coeFn_compLpL
    (derivativeL (compactDiscWeakL planes u)), derivativeL_compactDiscWeakL_ae planes u]
    with z hz hd
  change (conjWirtingerPartL.compLpL p discMeasure
    (derivativeL (compactDiscWeakL planes u))) z = _
  rw [hz, hd]
  simp [conjWirtingerPartL, planarDerivativeL_one, planarDerivativeL_I]

/-- The native residual and weak disc operator agree up to the conventional
nonzero scalar `-2i`, on the entire completed source space. -/
theorem compactDiscResidualL_eq_dbarL (u : CompactDiscW1p (p := p) planes) :
    compactDiscLpRead (compactDiscResidualL planes u) =
      (-2 * I : ℂ) • dbarL (compactDiscWeakL planes u) := by
  let A : (E × E × E) →L[ℝ] E :=
    ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) -
      I • ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))
  have hA : compactDiscResidualL planes u =ᵐ[discMeasure] fun z ↦ A (u.val z) := by
    have h : compactDiscResidualL planes u =ᵐ[surfaceMeasure compactDiscNorm Floer.openDisc]
        fun z ↦ A (u.val z) := A.coeFn_compLpL u.val
    exact (Measure.absolutelyContinuous_of_le (le_of_eq compactDiscNorm_measure.symm)).ae_eq h
  apply Lp.ext
  filter_upwards [compactDiscLpRead_ae (compactDiscResidualL planes u), hA,
    Lp.coeFn_smul (-2 * I : ℂ) (dbarL (compactDiscWeakL planes u)),
    dbarL_compactDiscWeakL_ae planes u] with z hr ha hs hd
  rw [hr, ha, hs, Pi.smul_apply, hd]
  change (u.val z).2.2 - I • (u.val z).2.1 =
    (-2 * I : ℂ) • ((2 : ℂ)⁻¹ • ((u.val z).2.1 + I • (u.val z).2.2))
  rw [smul_smul]
  have he : (-2 * I : ℂ) * (2 : ℂ)⁻¹ = -I := by ring
  rw [he, smul_add, smul_smul]
  simp only [neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]
  abel

/-- A native completed field solves the Cartesian Cauchy--Riemann equation
exactly when its weak graph readout is holomorphic. -/
theorem compactDiscResidualL_eq_zero_iff (u : CompactDiscW1p (p := p) planes) :
    compactDiscResidualL planes u = 0 ↔ dbarL (compactDiscWeakL planes u) = 0 := by
  have hscalar : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  constructor
  · intro hu
    have h := compactDiscResidualL_eq_dbarL planes u
    rw [hu, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hscalar
  · intro hu
    apply compactDiscLpRead_injective
    rw [map_zero, compactDiscResidualL_eq_dbarL, hu, smul_zero]

end JainFirst.NativeInterface.V2
