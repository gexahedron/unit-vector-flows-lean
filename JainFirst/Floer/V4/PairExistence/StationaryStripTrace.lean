module

public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
public import JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockCEnergy
import all JainFirst.Floer.V5.Native.Fredholm2Trace
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# The actual fourth-power trace on a complete strip model

The scalar closed-interval extension and scalar trace estimate apply after
a bounded linear functional attaining a given value. Integration and completion
then give the two literal boundary traces for arbitrary strip models.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open JainFirst.Native.Slice.Block (exists_C1_extension restrict_openStrip_eq_closedStrip)
open JainFirst.Floer.V5.Native

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Jet" => (E × E × E)
local notation "Raw" => (Lp (E × E × E) 4 (volume.restrict Floer.openStrip))
local notation "Edge" => (Lp E 4 (volume : Measure ℝ))

/-- The actual V2 weighted jet is continuous up to both sides on its declared core. -/
private theorem continuousOn_stripJet {ξ : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (δ : ℝ) :
    ContinuousOn (stripJet δ ξ) Floer.closedStrip := by
  have hd := hξ.continuousOn_fderivWithin uniqueDiff_closedStrip le_rfl
  have hs := hd.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  have ht := hd.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).continuousOn.smul
    (hξ.continuousOn.prodMk (hs.prodMk ht))

private theorem fourth_boundary_one {ξ : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (s c : ℝ) (hc : c = 0 ∨ c = 1) :
    ‖ξ (s, c)‖ ^ 4 ≤ ∫ t in Icc (0 : ℝ) 1, 7 * ‖stripJet 0 ξ (s, t)‖ ^ 4 := by
  obtain ⟨ℓ, hℓ, hℓv⟩ := exists_dual_vector'' ℝ (ξ (s, c))
  have hℓbound (v : E) : ‖ℓ v‖ ≤ ‖v‖ :=
    (ℓ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
  let g : ℝ → ℝ := fun t ↦ ℓ (ξ (s, t))
  have hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1) :=
    ℓ.contDiff.comp_contDiffOn (hξ.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ht))
  obtain ⟨G, hG, hGg, hGd⟩ := exists_C1_extension hg
  let η : ℝ × ℝ → ℝ := fun z ↦ G z.2
  have hη : ContDiff ℝ 1 η := hG.comp contDiff_snd
  have h := Floer.V5.Native.fourth_trace_slice_inner hη s
  have hv : ‖ξ (s, c)‖ ^ 4 ≤ ‖η (s, 0)‖ ^ 4 + ‖η (s, 1)‖ ^ 4 := by
    have hcv : ‖η (s, c)‖ = ‖ξ (s, c)‖ := by
      rw [show η (s, c) = ℓ (ξ (s, c)) from hGg (by rcases hc with rfl | rfl <;> simp)]
      simp only [hℓv, RCLike.ofReal_real_eq_id, id_eq, norm_norm]
    rw [← hcv]
    rcases hc with rfl | rfl
    · exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
    · exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
  have hjet (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖TauCeti.StripSobolev.jet η (s, t)‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
    have hn : Floer.closedStrip ∈ 𝓝 (s, t) :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
        (fun _ h ↦ Ioo_subset_Icc_self h)
    have hdξ := (hξ.contDiffAt hn).differentiableAt one_ne_zero
    have hdg : deriv g t = ℓ (fderiv ℝ ξ (s, t) (0, 1)) := by
      exact (ℓ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_right hdξ)).deriv
    have hdη := ((hG.differentiable one_ne_zero t).hasDerivAt).comp_hasFDerivAt
      (s, t) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hfdη : fderiv ℝ η (s, t) = deriv G t • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      hdη.fderiv
    have hval : ‖η (s, t)‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
      rw [show η (s, t) = ℓ (ξ (s, t)) from hGg (Ioo_subset_Icc_self ht)]
      apply (hℓbound _).trans
      simpa only [stripJet, zero_mul, Real.exp_zero, one_smul] using
        (norm_fst_le (ξ (s, t), fderivWithin ℝ ξ Floer.closedStrip (s, t) (1, 0),
          fderivWithin ℝ ξ Floer.closedStrip (s, t) (0, 1)))
    have htime : ‖deriv G t‖ ≤ ‖stripJet 0 ξ (s, t)‖ := by
      rw [hGd t ht, hdg]
      apply (hℓbound _).trans
      simpa only [stripJet, zero_mul, Real.exp_zero, one_smul,
        fderivWithin_of_mem_nhds hn] using
        (norm_snd_le (fderiv ℝ ξ (s, t) (1, 0), fderiv ℝ ξ (s, t) (0, 1))).trans
          (norm_snd_le (ξ (s, t), fderiv ℝ ξ (s, t) (1, 0),
            fderiv ℝ ξ (s, t) (0, 1)))
    have hsη : fderiv ℝ η (s, t) (1, 0) = 0 := by
      rw [hfdη]
      simp
    have htη : fderiv ℝ η (s, t) (0, 1) = deriv G t := by
      rw [hfdη]
      simp
    change max ‖η (s, t)‖
      (max ‖fderiv ℝ η (s, t) (1, 0)‖ ‖fderiv ℝ η (s, t) (0, 1)‖) ≤ _
    rw [hsη, htη, norm_zero]
    exact max_le hval (max_le (norm_nonneg _) htime)
  have hiη : IntegrableOn (fun t ↦ 7 * ‖TauCeti.StripSobolev.jet η (s, t)‖ ^ 4)
      (Icc (0 : ℝ) 1) :=
    (((TauCeti.StripSobolev.continuous_jet hη).comp
      (continuous_const.prodMk continuous_id)).norm.pow 4 |>.const_mul 7).integrableOn_Icc
  have hiξ : IntegrableOn (fun t ↦ 7 * ‖stripJet 0 ξ (s, t)‖ ^ 4)
      (Icc (0 : ℝ) 1) :=
    (((continuousOn_stripJet hξ 0).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht ↦ ht)).norm.pow 4 |>.const_mul 7).integrableOn_Icc
  apply hv.trans (h.trans ?_)
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  apply setIntegral_mono_on (hiη.mono_set Ioo_subset_Icc_self)
    (hiξ.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
  intro t ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hjet t ht) 4)
    (by norm_num)

/-- Both actual boundary values satisfy the fourth-power estimate in the V2 raw jet norm,
assuming only the smoothness within the closed strip required by V2. -/
private theorem strip_fourth_boundary_estimate {ξ : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (s : ℝ) :
    ‖ξ (s, 0)‖ ^ 4 + ‖ξ (s, 1)‖ ^ 4 ≤
      ∫ t in Icc (0 : ℝ) 1, 14 * ‖stripJet 0 ξ (s, t)‖ ^ 4 := by
  have h₀ := fourth_boundary_one hξ s 0 (Or.inl rfl)
  have h₁ := fourth_boundary_one hξ s 1 (Or.inr rfl)
  rw [integral_const_mul] at h₀ h₁ ⊢
  linarith

private theorem norm_stripJet_zero_le {ξ : ℝ × ℝ → E}
    {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖stripJet 0 ξ z‖ ≤ ‖stripJet δ ξ z‖ := by
  rw [stripJet, stripJet, zero_mul, Real.exp_zero, one_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg hδ (abs_nonneg _)))

private theorem fourth_boundary_weighted {ξ : ℝ × ℝ → E}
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

private theorem continuous_boundary {ξ : ℝ × ℝ → E}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Continuous (fun s ↦ ξ (s, c)) :=
  hξ.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ hc)

private theorem boundary_integral_bound {ξ : ℝ × ℝ → E}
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

private theorem boundary_norm_bound {ξ : ℝ × ℝ → E}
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

section Completion

variable [CompleteSpace E]

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)

local notation "W" => StripW1p δ planes 4

private def representedTrace (hδ : 0 ≤ δ) : smoothRepresented δ planes →ₗ[ℝ]
    Lp E 4 (volume : Measure ℝ) ×
      Lp E 4 (volume : Measure ℝ) where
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

omit [CompleteSpace E] in
private theorem norm_representedTrace_le (hδ : 0 ≤ δ) (a : smoothRepresented δ planes) :
    ‖representedTrace δ planes hδ a‖ ≤ 2 * ‖representedInclusion δ planes a‖ := by
  obtain ⟨h₀, h₁, hb⟩ := boundary_norm_bound (a.property.1.of_le (by simp)) hδ
    a.val.2.val a.property.2
  exact hb

/-- Both literal boundary traces on the growing strip completion at exponent four. -/
def stripTraceFourGrowing (hδ : 0 ≤ δ) : W →L[ℝ]
    Lp E 4 (volume : Measure ℝ) ×
      Lp E 4 (volume : Measure ℝ) :=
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
    (ξ : ℝ × ℝ → E) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → E × E × E)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    ((if side then (stripTraceFourGrowing δ planes hδ v).2
      else (stripTraceFourGrowing δ planes hδ v).1) : ℝ → E)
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

variable (hδ : 0 ≤ δ)

include hδ

/-- The actual bounded V2 trace on either one of the two boundary lines. -/
def stripTraceFourGrowingSide (side : Bool) : W →L[ℝ]
    Lp E 4 (volume : Measure ℝ) :=
  (if side then ContinuousLinearMap.snd ℝ Edge Edge
    else ContinuousLinearMap.fst ℝ Edge Edge).comp (stripTraceFourGrowing δ planes hδ)

/-- Each side trace has the same bound in the actual raw norm. -/
theorem norm_stripTraceFourGrowingSide_le (side : Bool) (v : W) :
    ‖stripTraceFourGrowingSide δ planes hδ side v‖ ≤ 2 * ‖v‖ := by
  cases side
  · exact (norm_fst_le _).trans (norm_stripTraceFourGrowing_le δ planes hδ v)
  · exact (norm_snd_le _).trans (norm_stripTraceFourGrowing_le δ planes hδ v)

/-- Every smooth represented section has its literal boundary value on the chosen side. -/
theorem stripTraceFourGrowingSide_realizes (side : Bool)
    (ξ : ℝ × ℝ → E) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → E × E × E)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    stripTraceFourGrowingSide δ planes hδ side v =ᵐ[volume]
      (fun s ↦ ξ (s, if side then 1 else 0)) := by
  cases side
  · exact stripTraceFourGrowing_realizes δ planes hδ false ξ v hξ hreal
  · exact stripTraceFourGrowing_realizes δ planes hδ true ξ v hξ hreal

/-- Exactly the side-trace existence clause of V2 `StripSectionChart.SectionRealized`,
on the literal growing strip completion. -/
theorem strip_growing_trace_acceptance (side : Bool) :
    ∃ trace : W →L[ℝ] Lp E 4 (volume : Measure ℝ),
      ∀ (ξ : ℝ × ℝ → E) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → E × E × E)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        (trace v : ℝ → E) =ᵐ[volume]
          (fun s ↦ ξ (s, if side then 1 else 0)) :=
  ⟨stripTraceFourGrowingSide δ planes hδ side,
    stripTraceFourGrowingSide_realizes δ planes hδ side⟩

end Completion

end JainFirst.NativeInterface.V2
