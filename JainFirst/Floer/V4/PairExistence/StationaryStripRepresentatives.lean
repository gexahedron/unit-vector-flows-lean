module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripGluingMorrey
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import all JainFirst.Native.BlockCEnergy
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Continuous values of the native weighted strip completion

Morrey's strip estimate controls each pointwise value by the actual growing
jet norm. The smooth value reader extends to the literal completed source.
Compact support of the generating core forces vanishing at both ends.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology BoundedContinuousFunction ZeroAtInfty

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open JainFirst.StripGluing.Sobolev

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual closed strip with its subspace topology. -/
abbrev ClosedStripDomain := {z : ℝ × ℝ // z ∈ Floer.closedStrip}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Jet := E × E × E
local notation "μ" => (volume.restrict Floer.openStrip)
private abbrev Raw := Lp (Jet (E := E)) 4 μ

omit [FiniteDimensional ℝ E] in
private theorem unweight_jet_on_openStrip {δ : ℝ} {ξ : ℝ × ℝ → E}
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    Real.exp (-δ * |z.1|) • stripJet δ ξ z = TauCeti.StripSobolev.jet ξ z := by
  have hn : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  rw [stripJet, smul_smul, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_smul,
    fderivWithin_of_mem_nhds hn, TauCeti.StripSobolev.jet_apply]

/-- The literal growing strip norm controls values up to both boundary lines. -/
theorem exists_growingStrip_value_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℝ × ℝ → E) (v : Lp (E × E × E) 4 μ),
      ContDiffOn ℝ 1 ξ Floer.closedStrip →
      (v : ℝ × ℝ → E × E × E) =ᵐ[μ] stripJet δ ξ →
      ∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_jet (V := E)
    (p := (4 : ℝ≥0)) (by norm_num)
  refine ⟨C, C.coe_nonneg, fun ξ v hξ hv z hz ↦ ?_⟩
  have hξi : ContDiffOn ℝ 1 ξ ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    hξ.mono (fun _ hw ↦ Ioo_subset_Icc_self hw.2)
  have hξc : ContinuousOn ξ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hξ.continuousOn.mono (fun _ hw ↦ hw.2)
  have hb := hC hξi hξc z ⟨mem_univ _, hz⟩
  rw [TauCeti.StripSobolev.stripMeasure, ← Native.Slice.Block.restrict_openStrip_eq_closedStrip]
    at hb
  have hw : (fun q ↦ Real.exp (-δ * |q.1|) • v q) =ᵐ[μ] TauCeti.StripSobolev.jet ξ := by
    filter_upwards [hv, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hvw hw
    rw [hvw, unweight_jet_on_openStrip hw]
  have hf : AEStronglyMeasurable (fun q ↦ Real.exp (-δ * |q.1|) • v q) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable v)
  have hle : eLpNorm (TauCeti.StripSobolev.jet ξ) 4 μ ≤ ‖v‖ₑ := by
    rw [← eLpNorm_congr_ae hw, Lp.eNorm_def]
    exact eLpNorm_mono_ae hf (ae_of_all _ fun q ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (abs_nonneg _))))
  have hfin : (C : ℝ≥0∞) * ‖v‖ₑ ≠ ⊤ := by finiteness
  have hm : (C : ℝ≥0∞) * eLpNorm (TauCeti.StripSobolev.jet ξ) 4 μ ≤
      (C : ℝ≥0∞) * ‖v‖ₑ := by gcongr
  have hr := ENNReal.toReal_mono hfin (hb.trans hm)
  simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using hr

private theorem uniqueDiff_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [he]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

omit [FiniteDimensional ℝ E] in
private theorem stripJet_add {ξ η : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip) (δ : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (ξ + η) z = stripJet δ ξ z + stripJet δ η z := by
  have hdξ := hξ.differentiableOn (by simp) z hz
  have hdη := hη.differentiableOn (by simp) z hz
  simp only [stripJet, fderivWithin_add (uniqueDiff_closedStrip z hz) hdξ hdη, Pi.add_apply,
    add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]

omit [FiniteDimensional ℝ E] in
private theorem stripJet_smul {ξ : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (δ a : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (a • ξ) z = a • stripJet δ ξ z := by
  have hdξ := hξ.differentiableOn (by simp) z hz
  rw [stripJet, stripJet, fderivWithin_const_smul (uniqueDiff_closedStrip z hz) hdξ]
  simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm]

section Completion

variable (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ E)

local notation "W" => StripW1p δ planes 4

def smoothRepresented : Submodule ℝ ((ℝ × ℝ → E) × W) where
  carrier := {a | ContDiffOn ℝ ∞ a.1 Floer.closedStrip ∧
    (a.2.val : ℝ × ℝ → (Jet (E := E))) =ᵐ[volume.restrict Floer.openStrip] stripJet δ a.1}
  zero_mem' := by
    refine ⟨contDiffOn_const, ?_⟩
    exact (Lp.coeFn_zero (Jet (E := E)) 4 (volume.restrict Floer.openStrip)).trans
      (ae_of_all _ fun z ↦ by simp [stripJet]; rfl)
  add_mem' := by
    rintro a b ⟨ha, hva⟩ ⟨hb, hvb⟩
    refine ⟨ha.add hb, ?_⟩
    filter_upwards [Lp.coeFn_add a.2.val b.2.val, hva, hvb,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hza hzb hzin
    change ((a.2.val + b.2.val : Raw (E := E)) : ℝ × ℝ → (Jet (E := E))) z = stripJet δ (a.1 + b.1) z
    rw [hz]
    simp only [Pi.add_apply]
    rw [hza, hzb, stripJet_add ha hb δ (Ioo_subset_Icc_self hzin)]
  smul_mem' := by
    rintro a b ⟨hb, hvb⟩
    refine ⟨hb.const_smul a, ?_⟩
    filter_upwards [Lp.coeFn_smul a b.2.val, hvb,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzb hzin
    change ((a • b.2.val : Raw (E := E)) : ℝ × ℝ → (Jet (E := E))) z = stripJet δ (a • b.1) z
    rw [hz]
    simp only [Pi.smul_apply]
    rw [hzb, stripJet_smul hb δ a (Ioo_subset_Icc_self hzin)]

def representedInclusion : smoothRepresented δ planes →ₗ[ℝ] W :=
  (LinearMap.snd ℝ _ _).comp (smoothRepresented δ planes).subtype

omit [FiniteDimensional ℝ E] in
theorem denseRange_representedInclusion : DenseRange (representedInclusion δ planes) := by
  let R := (LinearMap.range (representedInclusion δ planes)).map
    (StripW1p δ planes 4).subtype
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ R := by
    apply Submodule.span_le.mpr
    rintro v ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hv : v ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    exact ⟨⟨v, hv⟩, ⟨⟨(ξ, ⟨v, hv⟩), hξ, hreal⟩, rfl⟩, rfl⟩
  have hcl : W ≤ R.topologicalClosure :=
    Submodule.topologicalClosure_mono hspan
  intro v
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change v.val ∈ closure ((Subtype.val : W → Raw (E := E)) '' range (representedInclusion δ planes))
  have he : (R : Set (Raw (E := E))) = (Subtype.val : W → Raw (E := E)) '' range (representedInclusion δ planes) := by
    ext w
    rfl
  rw [← he]
  exact hcl v.property

private def stripRepresentedValue : smoothRepresented δ planes →ₗ[ℝ]
    (ClosedStripDomain →ᵇ E) where
  toFun a := by
    let C := Classical.choose (exists_growingStrip_value_bound (E := E) δ hδ)
    have hb := (Classical.choose_spec (exists_growingStrip_value_bound (E := E) δ hδ)).2
    exact BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ a.val.1 z.val)
      a.property.1.continuousOn.domRestrict (C * ‖a.val.2.val‖)
      (fun z ↦ hb a.val.1 a.val.2.val (a.property.1.of_le (by simp)) a.property.2 z.val z.property)
  map_add' a b := by ext z; rfl
  map_smul' a b := by ext z; rfl

private theorem stripRepresentedValue_apply (a : smoothRepresented δ planes)
    (z : ClosedStripDomain) : stripRepresentedValue δ hδ planes a z = a.val.1 z.val := by
  rfl

private theorem exists_norm_stripRepresentedValue_le :
    ∃ C : ℝ, ∀ a : smoothRepresented δ planes,
      ‖stripRepresentedValue δ hδ planes a‖ ≤ C * ‖representedInclusion δ planes a‖ := by
  obtain ⟨C, hC, hb⟩ := exists_growingStrip_value_bound (E := E) δ hδ
  refine ⟨C, fun a ↦ (BoundedContinuousFunction.norm_le
    (mul_nonneg hC (norm_nonneg _))).2 fun z ↦ ?_⟩
  rw [stripRepresentedValue_apply]
  exact hb a.val.1 a.val.2.val (a.property.1.of_le (by simp)) a.property.2 z.val z.property

private def completedRepresentative : W →L[ℝ] (ClosedStripDomain →ᵇ E) :=
  (stripRepresentedValue δ hδ planes).extendOfNorm (E := smoothRepresented δ planes)
    (Eₗ := W) (representedInclusion δ planes)

private theorem completedRepresentative_realizes (ξ : ℝ × ℝ → E) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → E × E × E)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) (z : ClosedStripDomain) :
    completedRepresentative δ hδ planes v z = ξ z.val := by
  let a : smoothRepresented δ planes := ⟨(ξ, v), hξ, hreal⟩
  have he := LinearMap.extendOfNorm_eq
    (f := stripRepresentedValue δ hδ planes) (e := representedInclusion δ planes)
    (denseRange_representedInclusion δ planes) (exists_norm_stripRepresentedValue_le δ hδ planes) a
  exact (congrArg (fun f : ClosedStripDomain →ᵇ E ↦ f z) he).trans
    (stripRepresentedValue_apply δ hδ planes a z)

private theorem stripRepresentative_boundary_mem
    (R : W →L[ℝ] (ClosedStripDomain →ᵇ E))
    (hR : ∀ (ξ : ℝ × ℝ → E) (v : W),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → E × E × E)
        =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripDomain, R v z = ξ z.val)
    (v : W) (side : Bool) (s : ℝ) :
    R v ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩ ∈
      planes side s := by
  let z : ClosedStripDomain :=
    ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩
  let ev := (BoundedContinuousFunction.evalCLM ℝ z).comp R
  let K := (planes side s).comap ev.toLinearMap
  have hK : IsClosed (K : Set W) :=
    (planes side s).isClosed_of_finiteDimensional.preimage ev.continuous
  let S := K.map (StripW1p δ planes 4).subtype
  have hι : Topology.IsClosedEmbedding (Subtype.val : W →
      Lp (E × E × E) 4
        (volume.restrict Floer.openStrip)) :=
    .subtypeVal (Submodule.isClosed_topologicalClosure _)
  have hS : IsClosed (S : Set (Lp (E × E × E)
      4 (volume.restrict Floer.openStrip))) := by
    change IsClosed ((Subtype.val : W → _) '' (K : Set W))
    exact hι.isClosedMap _ hK
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hw : w ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    change R ⟨w, hw⟩ z ∈ planes side s
    rw [hR ξ ⟨w, hw⟩ hξ hreal z]
    cases side
    · exact (hplanes s).1
    · exact (hplanes s).2
  have hW : W ≤ S := Submodule.topologicalClosure_minimal _ hspan hS
  obtain ⟨w, hw, hwv⟩ := hW v.property
  have hwv' : w = v := Subtype.ext hwv
  subst w
  exact hw

private def vanishingToBounded : C₀(ClosedStripDomain, E) →ₗ[ℝ]
    (ClosedStripDomain →ᵇ E) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
private theorem representative_range_vanishing
    (R : W →L[ℝ] (ClosedStripDomain →ᵇ E))
    (hR : ∀ (ξ : ℝ × ℝ → E) (v : W),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → E × E × E)
        =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ z : ClosedStripDomain, R v z = ξ z.val) (v : W) :
    R v ∈ vanishingToBounded.range := by
  let K := vanishingToBounded.range.comap R.toLinearMap
  have hK : IsClosed (K : Set W) :=
    ZeroAtInftyContinuousMap.isClosed_range_toBCF.preimage R.continuous
  let S := K.map (StripW1p δ planes 4).subtype
  have hι : Topology.IsClosedEmbedding (Subtype.val : W →
      Lp (E × E × E) 4
        (volume.restrict Floer.openStrip)) :=
    .subtypeVal (Submodule.isClosed_topologicalClosure _)
  have hS : IsClosed (S : Set (Lp (E × E × E)
      4 (volume.restrict Floer.openStrip))) := by
    change IsClosed ((Subtype.val : W → _) '' (K : Set W))
    exact hι.isClosedMap _ hK
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ S := by
    apply Submodule.span_le.mpr
    rintro w ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hw : w ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    have hsupp' : HasCompactSupport (fun z : ClosedStripDomain ↦ ξ z.val) :=
      hsupp.comp_isClosedEmbedding (Topology.IsClosedEmbedding.subtypeVal
        (isClosed_Icc.preimage continuous_snd))
    let f : C₀(ClosedStripDomain, E) :=
      ⟨⟨(fun z ↦ ξ z.val), hξ.continuousOn.domRestrict⟩, hsupp'.is_zero_at_infty⟩
    refine ⟨f, ?_⟩
    apply BoundedContinuousFunction.ext
    intro z
    change ξ z.val = R ⟨w, hw⟩ z
    exact (hR ξ ⟨w, hw⟩ hξ hreal z).symm
  have hW : W ≤ S := Submodule.topologicalClosure_minimal _ hspan hS
  obtain ⟨w, hw, hwv⟩ := hW v.property
  have hwv' : w = v := Subtype.ext hwv
  subst w
  exact hw

include hδ in
/-- Every actual completed section has a continuous value vanishing at infinity.
The reader agrees with every smooth raw jet and respects both boundary planes. -/
theorem exists_growingStrip_vanishingRepresentative :
    ∃ R : W →L[ℝ] C₀(ClosedStripDomain, E),
      (∀ (ξ : ℝ × ℝ → E) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → E × E × E) =ᵐ[μ] stripJet δ ξ →
        ∀ z : ClosedStripDomain, R v z = ξ z.val) ∧
      ∀ (v : W) (side : Bool) (s : ℝ),
        R v ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩ ∈
          planes side s := by
  let B := completedRepresentative δ hδ planes
  have hB := completedRepresentative_realizes δ hδ planes
  have hrange : ∀ v : W, ∃ f : C₀(ClosedStripDomain, E), f.toBCF = B v :=
    representative_range_vanishing δ planes B hB
  choose r hr using hrange
  have hι := ZeroAtInftyContinuousMap.toBCF_injective ClosedStripDomain E
  let R₀ : W →ₗ[ℝ] C₀(ClosedStripDomain, E) :=
    { toFun := r
      map_add' a b := hι (by
        change (r (a + b)).toBCF = (r a).toBCF + (r b).toBCF
        rw [hr, hr, hr, map_add])
      map_smul' a b := hι (by
        change (r (a • b)).toBCF = a • (r b).toBCF
        rw [hr, hr, map_smul]) }
  have hnorm (v : W) : ‖R₀ v‖ = ‖B v‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, show (R₀ v).toBCF = B v from hr v]
  let R := R₀.mkContinuous ‖B‖ (fun v ↦ by rw [hnorm]; exact B.le_opNorm v)
  have hRB (v : W) (z : ClosedStripDomain) : R v z = B v z :=
    congrArg (fun f : ClosedStripDomain →ᵇ E ↦ f z) (hr v)
  refine ⟨R, ?_, ?_⟩
  · intro ξ v hξ hreal z
    exact (hRB v z).trans (hB ξ v hξ hreal z)
  · intro v side s
    rw [hRB]
    exact stripRepresentative_boundary_mem δ planes B hB v side s

end Completion

end JainFirst.NativeInterface.V2
