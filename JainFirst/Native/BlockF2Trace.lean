module

public import JainFirst.Native.BlockF2TraceBound
public import Mathlib.Analysis.Normed.Operator.Extend
import all JainFirst.Native.BlockCEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V5.Native.Fredholm2Trace
import all JainFirst.Floer.Strip
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all Mathlib.Basic.Real.Basic
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded traces on the actual V2 block completion

The source is the literal closed-span completion of two-ended growing jets with
curved boundary planes. The trace estimate holds for every smooth represented
section, without requiring a globally smooth extension or compact support.
Extension from the dense represented subspace therefore gives exactly the trace
agreement required by V2, including its quantification over all smooth witnesses.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2 JainFirst.Floer.V5.Native

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem uniqueDiff_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [he]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

private abbrev Jet := CornerCoordinates × CornerCoordinates × CornerCoordinates

private abbrev Raw := Lp Jet 4 (volume.restrict Floer.openStrip)

private theorem norm_stripJet_zero_le {ξ : ℝ × ℝ → CornerCoordinates}
    {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖stripJet 0 ξ z‖ ≤ ‖stripJet δ ξ z‖ := by
  rw [stripJet, stripJet, zero_mul, Real.exp_zero, one_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hδ (abs_nonneg _)))

private theorem fourth_boundary_weighted {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ r in Icc (0 : ℝ) 1, 14 * ‖stripJet δ ξ (s, r)‖ ^ 4 := by
  apply (strip_fourth_boundary_estimate hξ s).trans
  have hi (a : ℝ) : IntegrableOn (fun r ↦ 14 * ‖stripJet a ξ (s, r)‖ ^ 4)
      (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_Icc
    exact (((continuousOn_stripJet hξ a).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr ↦ hr)).norm.pow 4).const_mul 14
  exact setIntegral_mono_on (hi 0) (hi δ) measurableSet_Icc
    (fun r _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_stripJet_zero_le hδ (s, r)) 4) (by norm_num))

private theorem continuous_boundary {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Continuous (fun s ↦ ξ (s, c)) :=
  hξ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ hc)

private theorem boundary_integral_bound {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) {δ : ℝ} (hδ : 0 ≤ δ)
    (v : Raw) (hreal : (v : ℝ × ℝ → Jet)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    MemLp (fun s ↦ ξ (s, 0)) 4 volume ∧ MemLp (fun s ↦ ξ (s, 1)) 4 volume ∧
      (∫ s, ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4) ≤ 14 * ‖v‖ ^ 4 := by
  have hi : Integrable (fun z ↦ 14 * ‖v z‖ ^ 4)
      (volume.restrict Floer.openStrip) :=
    ((Lp.memLp v).integrable_norm_pow (by norm_num)).const_mul 14
  have hμ : volume.restrict Floer.openStrip =
      (volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) :=
    restrict_openStrip_eq_closedStrip.trans TauCeti.StripSobolev.stripMeasure_eq_prod
  have hip := hi
  conv at hip => rhs; rw [hμ]
  have hrp := hreal
  conv at hrp => arg 1; rw [hμ]
  have hbound : ∀ᵐ s : ℝ ∂volume, ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ r in Icc (0 : ℝ) 1, 14 * ‖v (s, r)‖ ^ 4 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hrp] with s hs
    apply (fourth_boundary_weighted hξ hδ s).trans_eq
    apply integral_congr_ae
    filter_upwards [hs] with r hr
    rw [hr]
  have hc (c : ℝ) (hc : c = 0 ∨ c = 1) :
      MemLp (fun s ↦ ξ (s, c)) 4 volume := by
    have hcont := continuous_boundary hξ (c := c)
      (by rcases hc with rfl | rfl <;> simp)
    have hiξ : Integrable (fun s ↦ ‖ξ (s, c)‖ ^ 4) volume := by
      apply hip.integral_prod_left.mono_nonneg (hcont.norm.pow 4).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)
      filter_upwards [hbound] with s hs
      apply le_trans _ hs
      rcases hc with rfl | rfl
      · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 4)
      · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) 4)
    apply (integrable_norm_rpow_iff hcont.aestronglyMeasurable
      (p := (4 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hiξ
  have h₀ := hc 0 (Or.inl rfl)
  have h₁ := hc 1 (Or.inr rfl)
  refine ⟨h₀, h₁, ?_⟩
  calc
    (∫ s, ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4) ≤
        ∫ s, ∫ r in Icc (0 : ℝ) 1, 14 * ‖v (s, r)‖ ^ 4 :=
      integral_mono_ae ((h₀.integrable_norm_pow (by norm_num)).add
        (h₁.integrable_norm_pow (by norm_num))) hip.integral_prod_left hbound
    _ = ∫ z, 14 * ‖v z‖ ^ 4 ∂volume.restrict Floer.openStrip := by
      let vf : ℝ × ℝ → Jet := v
      change (∫ s, ∫ r in Icc (0 : ℝ) 1, 14 * ‖vf (s, r)‖ ^ 4) =
        ∫ z, 14 * ‖vf z‖ ^ 4 ∂volume.restrict Floer.openStrip
      rw [hμ, integral_prod _ hip]
    _ = 14 * ‖v‖ ^ 4 := by rw [integral_const_mul, integral_norm_four]

private theorem boundary_norm_bound {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) {δ : ℝ} (hδ : 0 ≤ δ)
    (v : Raw) (hreal : (v : ℝ × ℝ → Jet)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    ∃ (h₀ : MemLp (fun s ↦ ξ (s, 0)) 4 volume)
      (h₁ : MemLp (fun s ↦ ξ (s, 1)) 4 volume),
      ‖(h₀.toLp _, h₁.toLp _)‖ ≤ 2 * ‖v‖ := by
  obtain ⟨h₀, h₁, hb⟩ := boundary_integral_bound hξ hδ v hreal
  rw [integral_add (h₀.integrable_norm_pow (by norm_num))
    (h₁.integrable_norm_pow (by norm_num)), integral_norm_four_toLp h₀,
    integral_norm_four_toLp h₁] at hb
  have hle (a : ℝ) (ha : 0 ≤ a) (h : a ^ 4 ≤ 14 * ‖v‖ ^ 4) : a ≤ 2 * ‖v‖ := by
    apply (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1
    nlinarith [pow_nonneg (norm_nonneg v) 4]
  refine ⟨h₀, h₁, ?_⟩
  change max ‖h₀.toLp _‖ ‖h₁.toLp _‖ ≤ _
  exact max_le (hle _ (norm_nonneg _) (by nlinarith [pow_nonneg (norm_nonneg (h₁.toLp _)) 4]))
    (hle _ (norm_nonneg _) (by nlinarith [pow_nonneg (norm_nonneg (h₀.toLp _)) 4]))

private theorem stripJet_add {ξ η : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hη : ContDiffOn ℝ ∞ η Floer.closedStrip) (δ : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (ξ + η) z = stripJet δ ξ z + stripJet δ η z := by
  have hdξ := hξ.differentiableOn (by simp) z hz
  have hdη := hη.differentiableOn (by simp) z hz
  simp only [stripJet, fderivWithin_add (uniqueDiff_closedStrip z hz) hdξ hdη, Pi.add_apply,
    add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]

private theorem stripJet_smul {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (δ a : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (a • ξ) z = a • stripJet δ ξ z := by
  have hdξ := hξ.differentiableOn (by simp) z hz
  rw [stripJet, stripJet, fderivWithin_const_smul (uniqueDiff_closedStrip z hz) hdξ]
  simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm]

section Completion

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)

local notation "W" => StripW1p δ planes 4

private def smoothRepresented : Submodule ℝ ((ℝ × ℝ → CornerCoordinates) × W) where
  carrier := {a | ContDiffOn ℝ ∞ a.1 Floer.closedStrip ∧
    (a.2.val : ℝ × ℝ → Jet) =ᵐ[volume.restrict Floer.openStrip] stripJet δ a.1}
  zero_mem' := by
    refine ⟨contDiffOn_const, ?_⟩
    exact (Lp.coeFn_zero Jet 4 (volume.restrict Floer.openStrip)).trans
      (ae_of_all _ fun z ↦ by simp [stripJet]; rfl)
  add_mem' := by
    rintro a b ⟨ha, hva⟩ ⟨hb, hvb⟩
    refine ⟨ha.add hb, ?_⟩
    filter_upwards [Lp.coeFn_add a.2.val b.2.val, hva, hvb,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hza hzb hzin
    change ((a.2.val + b.2.val : Raw) : ℝ × ℝ → Jet) z = stripJet δ (a.1 + b.1) z
    rw [hz]
    simp only [Pi.add_apply]
    rw [hza, hzb, stripJet_add ha hb δ (Ioo_subset_Icc_self hzin)]
  smul_mem' := by
    rintro a b ⟨hb, hvb⟩
    refine ⟨hb.const_smul a, ?_⟩
    filter_upwards [Lp.coeFn_smul a b.2.val, hvb,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzb hzin
    change ((a • b.2.val : Raw) : ℝ × ℝ → Jet) z = stripJet δ (a • b.1) z
    rw [hz]
    simp only [Pi.smul_apply]
    rw [hzb, stripJet_smul hb δ a (Ioo_subset_Icc_self hzin)]

private def representedInclusion : smoothRepresented δ planes →ₗ[ℝ] W :=
  (LinearMap.snd ℝ _ _).comp (smoothRepresented δ planes).subtype

private theorem denseRange_representedInclusion : DenseRange (representedInclusion δ planes) := by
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
  change v.val ∈ closure ((Subtype.val : W → Raw) '' range (representedInclusion δ planes))
  have he : (R : Set Raw) = (Subtype.val : W → Raw) '' range (representedInclusion δ planes) := by
    ext w
    rfl
  rw [← he]
  exact hcl v.property

private def representedTrace (hδ : 0 ≤ δ) : smoothRepresented δ planes →ₗ[ℝ]
    Lp CornerCoordinates 4 (volume : Measure ℝ) ×
      Lp CornerCoordinates 4 (volume : Measure ℝ) where
  toFun a := by
    have h := boundary_integral_bound (a.property.1.of_le (by simp)) hδ a.val.2.val a.property.2
    exact (h.1.toLp _, h.2.1.toLp _)
  map_add' a b := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, ← MemLp.toLp_add] <;>
      apply MemLp.toLp_congr <;> exact ae_of_all _ fun _ ↦ rfl
  map_smul' a b := by
    apply Prod.ext <;> simp only [RingHom.id_apply, Prod.smul_fst,
      Prod.smul_snd, ← MemLp.toLp_const_smul] <;>
      apply MemLp.toLp_congr <;> exact ae_of_all _ fun _ ↦ rfl

private theorem norm_representedTrace_le (hδ : 0 ≤ δ) (a : smoothRepresented δ planes) :
    ‖representedTrace δ planes hδ a‖ ≤ 2 * ‖representedInclusion δ planes a‖ := by
  obtain ⟨h₀, h₁, hb⟩ := boundary_norm_bound (a.property.1.of_le (by simp)) hδ
    a.val.2.val a.property.2
  exact hb

/-- Both boundary traces on the literal V2 growing block completion at exponent four. -/
def stripTraceFourGrowing (hδ : 0 ≤ δ) : W →L[ℝ]
    Lp CornerCoordinates 4 (volume : Measure ℝ) ×
      Lp CornerCoordinates 4 (volume : Measure ℝ) :=
  (representedTrace δ planes hδ).extendOfNorm (E := smoothRepresented δ planes)
    (Eₗ := W) (representedInclusion δ planes)

/-- The completed boundary trace is bounded by twice the actual growing raw norm. -/
theorem norm_stripTraceFourGrowing_le (hδ : 0 ≤ δ) (v : W) :
    ‖stripTraceFourGrowing δ planes hδ v‖ ≤ 2 * ‖v‖ := by
  refine (denseRange_representedInclusion δ planes).induction_on v
    (isClosed_le ((stripTraceFourGrowing δ planes hδ).continuous.norm)
      (continuous_const.mul continuous_norm)) fun a ↦ ?_
  have he := LinearMap.extendOfNorm_eq
    (f := representedTrace δ planes hδ) (e := representedInclusion δ planes)
    (denseRange_representedInclusion δ planes)
    ⟨2, norm_representedTrace_le δ planes hδ⟩ a
  change stripTraceFourGrowing δ planes hδ (representedInclusion δ planes a) =
    representedTrace δ planes hδ a at he
  rw [he]
  exact norm_representedTrace_le δ planes hδ a

/-- The literal V2 trace acceptance: every smooth represented section has its actual
two boundary values, without a compact-support hypothesis. -/
theorem stripTraceFourGrowing_realizes (hδ : 0 ≤ δ) (side : Bool)
    (ξ : ℝ × ℝ → CornerCoordinates) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    ((if side then (stripTraceFourGrowing δ planes hδ v).2
      else (stripTraceFourGrowing δ planes hδ v).1) : ℝ → CornerCoordinates)
      =ᵐ[volume] (fun s ↦ ξ (s, if side then 1 else 0)) := by
  let a : smoothRepresented δ planes := ⟨(ξ, v), hξ, hreal⟩
  have he := LinearMap.extendOfNorm_eq
    (f := representedTrace δ planes hδ) (e := representedInclusion δ planes)
    (denseRange_representedInclusion δ planes)
    ⟨2, norm_representedTrace_le δ planes hδ⟩ a
  change stripTraceFourGrowing δ planes hδ v = representedTrace δ planes hδ a at he
  rw [he]
  cases side
  · exact (boundary_integral_bound (hξ.of_le (by simp)) hδ v.val hreal).1.coeFn_toLp
  · exact (boundary_integral_bound (hξ.of_le (by simp)) hδ v.val hreal).2.1.coeFn_toLp

end Completion

end JainFirst.Native.Slice.Block
