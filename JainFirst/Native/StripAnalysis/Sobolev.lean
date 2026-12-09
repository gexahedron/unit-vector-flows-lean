module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripGluingWeak
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.StripGluingWeak
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Weak derivatives in the literal V2 strip completion

The raw growing weighted jets in `V2.StripW1p` have genuine weak derivatives after
removing the weight. These derivatives determine both completed derivative slots from the value. The
proof works for a Banach fibre and arbitrary moving boundary planes.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2 StripGluing.Sobolev

/-- The actual open strip, with the same open-set structure as the native equation. -/
def stripInterior : Opens (ℝ × ℝ) :=
  ⟨Floer.openStrip, isOpen_Ioo.preimage continuous_snd⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Jet" => (V × V × V)
private abbrev JetLp (W : Type) [NormedAddCommGroup W] (p : ℝ≥0∞) :=
  Lp (W × W × W) p (volume.restrict Floer.openStrip)

private theorem unweight_bound {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) :
    |Real.exp (-δ * |s|)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (abs_nonneg s)

private def unweightField (δ : ℝ) (z : ℝ × ℝ) : Jet →L[ℝ] Jet :=
  Real.exp (-δ * |z.1|) • ContinuousLinearMap.id ℝ Jet

private theorem memLp_unweightField (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (unweightField (V := V) δ) ∞ (volume.restrict Floer.openStrip) := by
  have hc : Continuous (unweightField (V := V) δ) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst.abs)).smul continuous_const
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [unweightField, norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ContinuousLinearMap.norm_id_le).trans (unweight_bound hδ z.1)

private def unweightCoeff (δ : ℝ) (hδ : 0 ≤ δ) :
    Lp (Jet →L[ℝ] Jet) ∞ (volume.restrict Floer.openStrip) :=
  (memLp_unweightField (V := V) δ hδ).toLp (unweightField (V := V) δ)

private def unweightRawL (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : (JetLp V p) →L[ℝ] (JetLp V p) :=
  Lp.operatorMultiplication p (unweightCoeff (V := V) δ hδ)

private theorem unweightRawL_ae (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : (JetLp V p)) :
    unweightRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (-δ * |z.1|) • v z := by
  have hc := (memLp_unweightField (V := V) δ hδ).coeFn_toLp
  filter_upwards [Lp.operatorMultiplication_ae (unweightCoeff (V := V) δ hδ) v, hc]
    with z hz hc
  rw [show unweightRawL (V := V) δ hδ p v z = (unweightCoeff (V := V) δ hδ) z (v z) from hz]
  rw [show (unweightCoeff (V := V) δ hδ) z =
    Real.exp (-δ * |z.1|) • ContinuousLinearMap.id ℝ Jet from hc]
  rfl

private def valueRawL (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (JetLp V p) →L[ℝ] Lp V p (volume.restrict Floer.openStrip) :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL
    p (volume.restrict Floer.openStrip)).comp (unweightRawL (V := V) δ hδ p)

private def derivativeRawL (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (JetLp V p) →L[ℝ] Lp (ℝ × ℝ →L[ℝ] V) p
      (volume.restrict Floer.openStrip) :=
  (jetDerivativeL.compLpL p (volume.restrict Floer.openStrip)).comp (unweightRawL (V := V) δ hδ p)

private theorem valueRawL_ae (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : (JetLp V p)) :
    valueRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (-δ * |z.1|) • (v z).1 := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V
    (V × V)).coeFn_compLpL (unweightRawL (V := V) δ hδ p v),
    unweightRawL_ae δ hδ p v] with z hz hu
  change ((ContinuousLinearMap.fst ℝ V _).compLpL p _
    (unweightRawL (V := V) δ hδ p v)) z = _
  rw [hz, hu]
  rfl

private theorem derivativeRawL_ae (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : (JetLp V p)) :
    derivativeRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (-δ * |z.1|) • jetDerivativeL (v z) := by
  filter_upwards [jetDerivativeL.coeFn_compLpL (unweightRawL (V := V) δ hδ p v),
    unweightRawL_ae δ hδ p v] with z hz hu
  change (jetDerivativeL.compLpL p _ (unweightRawL (V := V) δ hδ p v)) z = _
  rw [hz, hu, map_smul]

variable [CompleteSpace V]

private def weakGraph (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (JetLp V p) →L[ℝ] WeakDerivStepJetLp volume stripInterior p ((JetLp V p)) V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ _).prod (derivativeRawL (V := V) δ hδ p))

omit [CompleteSpace V] in
private theorem stripJet_unweight {δ : ℝ} {ξ : ℝ × ℝ → V}
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    Real.exp (-δ * |z.1|) • stripJet δ ξ z =
      TauCeti.StripSobolev.jet ξ z := by
  have hn : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  rw [stripJet, smul_smul, ← Real.exp_add]
  simp only [neg_mul, neg_add_cancel, Real.exp_zero, one_smul,
    fderivWithin_of_mem_nhds hn, TauCeti.StripSobolev.jet_apply]

private theorem weakGraph_mem_core (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : (JetLp V p)}
    (hv : v ∈ stripCore δ planes p) :
    weakGraph (V := V) δ hδ p v ∈ weakDerivStepSubmodule volume stripInterior p
      (valueRawL (V := V) δ hδ p) := by
  obtain ⟨ξ, hξ, -, -, hvξ⟩ := hv
  have hraw : unweightRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip]
      TauCeti.StripSobolev.jet ξ := by
    filter_upwards [unweightRawL_ae δ hδ p v, hvξ,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hξz hzin
    rw [hz, hξz, stripJet_unweight hzin]
  have hval : valueRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip] ξ := by
    filter_upwards [valueRawL_ae δ hδ p v, unweightRawL_ae δ hδ p v, hraw]
      with z hvz huz hjz
    rw [hvz]
    have he := congrArg Prod.fst (huz.symm.trans hjz)
    simpa only [Prod.smul_fst, TauCeti.StripSobolev.jet_apply] using he
  have hder : derivativeRawL (V := V) δ hδ p v =ᵐ[volume.restrict Floer.openStrip]
      fderiv ℝ ξ := by
    filter_upwards [jetDerivativeL.coeFn_compLpL (unweightRawL (V := V) δ hδ p v), hraw]
      with z hdz hξz
    change (jetDerivativeL.compLpL p _ (unweightRawL (V := V) δ hδ p v)) z = _
    rw [hdz, hξz, jetDerivativeL_jet]
  rw [mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn]
  change HasWeakFDerivOn volume stripInterior (valueRawL (V := V) δ hδ p v)
    (derivativeRawL (V := V) δ hδ p v)
  have hs : ContDiffOn ℝ 1 ξ (stripInterior : Set (ℝ × ℝ)) :=
    (hξ.of_le (by simp)).mono (fun _ h ↦ Ioo_subset_Icc_self h)
  exact ((hs.hasWeakFDerivOn_fderiv (μ := volume) (Ω := stripInterior)).congr_ae
    hval.symm).congr_ae_deriv hder.symm

/-- Every literal V2 completed strip jet has the indicated genuine weak derivative.
The argument uses only the topology of the weighted completion. -/
theorem stripW1p_hasWeakFDeriv (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : StripW1p δ planes p) :
    HasWeakFDerivOn volume stripInterior
      (fun z ↦ Real.exp (-δ * |z.1|) • (v.val z).1)
      (fun z ↦ Real.exp (-δ * |z.1|) • jetDerivativeL (v.val z)) := by
  let S := (weakDerivStepSubmodule volume stripInterior p (valueRawL (V := V) δ hδ p)).toSubmodule.comap
    (weakGraph (V := V) δ hδ p).toLinearMap
  have hS : IsClosed (S : Set ((JetLp V p))) :=
    (weakDerivStepSubmodule volume stripInterior p (valueRawL (V := V) δ hδ p)).isClosed.preimage
      (weakGraph (V := V) δ hδ p).continuous
  have hspan : Submodule.span ℝ (stripCore δ planes p) ≤ S :=
    Submodule.span_le.2 (fun v hv ↦ weakGraph_mem_core δ hδ planes p hv)
  have hmem : v.val ∈ S :=
    (Submodule.topologicalClosure_minimal _ hspan hS) v.property
  change weakGraph (V := V) δ hδ p v.val ∈
    weakDerivStepSubmodule volume stripInterior p (valueRawL (V := V) δ hδ p) at hmem
  have hw := (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn
    (valueRawL (V := V) δ hδ p) (weakGraph (V := V) δ hδ p v.val)).1 hmem
  change HasWeakFDerivOn volume stripInterior (valueRawL (V := V) δ hδ p v.val)
    (derivativeRawL (V := V) δ hδ p v.val) at hw
  exact (hw.congr_ae (valueRawL_ae δ hδ p v.val)).congr_ae_deriv
    (derivativeRawL_ae δ hδ p v.val)

/-- The genuine unweighted value of a literal V2 completed strip section. -/
def stripSobolevValue (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ planes p →L[ℝ] Lp V p (volume.restrict Floer.openStrip) :=
  (valueRawL (V := V) δ hδ p).comp (StripW1p δ planes p).subtypeL

omit [CompleteSpace V] in
/-- Removing the growing weight gives the actual value almost everywhere. -/
theorem stripSobolevValue_ae (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : StripW1p δ planes p) :
    stripSobolevValue δ hδ planes p v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (-δ * |z.1|) • (v.val z).1 :=
  valueRawL_ae δ hδ p v.val

omit [CompleteSpace V] in
/-- The unweighted value map has norm at most one in the raw jet norm. -/
theorem norm_stripSobolevValue_le (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : StripW1p δ planes p) :
    ‖stripSobolevValue δ hδ planes p v‖ ≤ ‖v‖ := by
  have h : ‖stripSobolevValue δ hδ planes p v‖ ≤ 1 * ‖v.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [stripSobolevValue_ae δ hδ planes p v] with z hz
    rw [hz, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (unweight_bound hδ z.1) (norm_nonneg _)).trans
      (by simpa only [one_mul] using norm_fst_le (v.val z))
  simpa only [one_mul, Submodule.norm_coe] using h

/-- The zero value has no independent derivative slots in the native completion. -/
theorem stripW1p_eq_zero_of_value_eq_zero (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : StripW1p δ planes p)
    (hv : stripSobolevValue δ hδ planes p v = 0) : v = 0 := by
  have hval : (fun z ↦ Real.exp (-δ * |z.1|) • (v.val z).1)
      =ᵐ[volume.restrict Floer.openStrip] 0 := by
    have h := (stripSobolevValue_ae δ hδ planes p v).symm
    rw [hv] at h
    exact h.trans (Lp.coeFn_zero V p (volume.restrict Floer.openStrip))
  have hweak := (stripW1p_hasWeakFDeriv δ hδ planes p v).congr_ae hval
  have hder := hweak.ae_eq (hasWeakFDerivOn_zero (μ := volume) (Ω := stripInterior))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hval, hder, Lp.coeFn_zero Jet p (volume.restrict Floer.openStrip)]
    with z hz hd hz₀
  have hv₀ : (v.val z).1 = 0 :=
    (smul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _)
  have hd₀ : jetDerivativeL (v.val z) = 0 :=
    (smul_eq_zero.mp hd).resolve_left (Real.exp_ne_zero _)
  have hs : (v.val z).2.1 = 0 := by
    simpa only [jetDerivativeL_apply, one_smul, zero_smul, add_zero,
      zero_apply] using DFunLike.congr_fun hd₀ (1, 0)
  have ht : (v.val z).2.2 = 0 := by
    simpa only [jetDerivativeL_apply, one_smul, zero_smul, zero_add,
      zero_apply] using DFunLike.congr_fun hd₀ (0, 1)
  exact (Prod.ext hv₀ (Prod.ext hs ht)).trans hz₀.symm

/-- Equality of genuine values determines equality of native completed strip sections. -/
theorem stripSobolevValue_injective (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Injective (stripSobolevValue δ hδ planes p) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply stripW1p_eq_zero_of_value_eq_zero δ hδ planes p
  rw [map_sub, huv, sub_self]

end JainFirst.Native.StripAnalysis
