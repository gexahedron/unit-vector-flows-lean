module

public import JainFirst.Native.BlockG2NativeError
public import JainFirst.Native.StripAnalysis.JetOperator
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-! Translation of the genuine unweighted strip completion carries both
moving edge planes to their actual translated readings. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology Pointwise

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

theorem measurePreserving_nativeStripShift (a : ℝ) :
    MeasurePreserving (fun z : Point ↦ z + (a,0)) ν ν := by
  rw [← Native.BlockG2.stripMeasure_eq_v2]
  exact TauCeti.StripSobolev.measurePreserving_add_strip a

/-- Translation on the original equation measure is an exact isometry. -/
def nativeStripTranslateLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) :
    Lp E p ν ≃ₗᵢ[ℝ] Lp E p ν :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_nativeStripShift a)
    (measurePreserving_nativeStripShift (-a))
    (EventuallyEq.of_eq (funext fun z ↦ by ext <;> simp))

/-- Its almost-everywhere representative is the actual translated field. -/
theorem nativeStripTranslateLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) (x : Lp E p ν) :
    nativeStripTranslateLp p a x =ᵐ[ν] fun z ↦ x (z + (a,0)) := by
  unfold nativeStripTranslateLp
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

theorem nativeStripTranslateLp_neg_cancel (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) (x : Lp E p ν) :
    nativeStripTranslateLp p a (nativeStripTranslateLp p (-a) x) = x := by
  apply Lp.ext
  filter_upwards [nativeStripTranslateLp_ae p a (nativeStripTranslateLp p (-a) x),
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      (nativeStripTranslateLp_ae p (-a) x)] with z h₁ h₂
  rw [h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂,add_assoc,show ((a,0) : Point) + (-a,0) = 0 from by ext <;> simp,add_zero]

theorem norm_nativeStripTranslateLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ) :
    ‖(nativeStripTranslateLp (E := E) p a).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    change ‖nativeStripTranslateLp p a x‖ ≤ 1 * ‖x‖
    rw [LinearIsometryEquiv.norm_map,one_mul]

/-- Translate the two trace data by the same change of coordinate. -/
@[expose] def shiftedStripPlanes (P : PlaneField) (a : ℝ) : PlaneField :=
  fun side s ↦ P side (s+a)

private theorem closedStrip_vadd (a : ℝ) : ((a,0) : Point) +ᵥ Floer.closedStrip = Floer.closedStrip := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ((a,0) + w).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,zero_add]
    exact hw
  · intro hz
    refine ⟨z - (a,0),?_,?_⟩
    · change (z - (a,0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_sub,sub_zero]
      exact hz
    · change (a,0) + (z - (a,0)) = z
      abel

/-- The literal jet is translated, with its exact within-strip derivative. -/
theorem unweightedStripJet_translate (ξ : Point → E) (a : ℝ) (z : Point) :
    stripJet 0 (fun w ↦ ξ (w + (a,0))) z = stripJet 0 ξ (z + (a,0)) := by
  have hD : fderivWithin ℝ (fun w ↦ ξ (w + (a,0))) Floer.closedStrip z =
      fderivWithin ℝ ξ Floer.closedStrip (z + (a,0)) := by
    rw [fderivWithin_comp_add_right,closedStrip_vadd]
  simp only [stripJet,hD,zero_mul,Real.exp_zero,one_smul]

private theorem nativeStripTranslateLp_mem_core (P : PlaneField) (a : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : Lp Jet p ν} (hx : x ∈ stripCore 0 P p) :
    nativeStripTranslateLp p a x ∈ stripCore 0 (shiftedStripPlanes P a) p := by
  obtain ⟨ξ,hξ,hSupp,hP,hξval⟩ := hx
  have hS (z : Point) (hz : z ∈ Floer.closedStrip) : z + (a,0) ∈ Floer.closedStrip := by
    change (z + (a,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz
  refine ⟨fun z ↦ ξ (z + (a,0)), hξ.comp (contDiff_id.add contDiff_const).contDiffOn hS,
    hSupp.comp_homeomorph (Homeomorph.addRight (a,(0 : ℝ))), ?_, ?_⟩
  · intro s
    simpa only [shiftedStripPlanes,Prod.mk_add_mk,zero_add,add_zero] using hP (s+a)
  · filter_upwards [nativeStripTranslateLp_ae p a x,
      (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp hξval] with z hL hξz
    rw [hL,unweightedStripJet_translate]
    exact hξz

private theorem nativeStripTranslateLp_mem_source (P : PlaneField) (a : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {x : Lp Jet p ν} (hx : x ∈ StripW1p 0 P p) :
    nativeStripTranslateLp p a x ∈ StripW1p 0 (shiftedStripPlanes P a) p := by
  let S := (StripW1p 0 (shiftedStripPlanes P a) p).comap (nativeStripTranslateLp p a).toLinearEquiv.toLinearMap
  have hS : IsClosed (S : Set (Lp Jet p ν)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (nativeStripTranslateLp p a).continuous
  have hs : Submodule.span ℝ (stripCore 0 P p) ≤ S := by
    apply Submodule.span_le.2
    intro y hy
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (nativeStripTranslateLp_mem_core P a p hy))
  exact (Submodule.topologicalClosure_minimal _ hs hS) hx

/-- Actual longitudinal shift on the native source, with the full product
jet norm and both translated boundary conditions. -/
def translateStripSource (P : PlaneField) (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p 0 P p →L[ℝ] StripW1p 0 (shiftedStripPlanes P a) p :=
  (((nativeStripTranslateLp p a).toLinearIsometry.toContinuousLinearMap).comp (StripW1p 0 P p).subtypeL).codRestrict _
    (fun v ↦ nativeStripTranslateLp_mem_source P a p v.property)

theorem translateStripSource_ae (P : PlaneField) (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p 0 P p) : (translateStripSource P a p x).val =ᵐ[ν] fun z ↦ x.val (z + (a,0)) :=
  nativeStripTranslateLp_ae p a x.val

@[simp] theorem norm_translateStripSource_apply (P : PlaneField) (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p 0 P p) : ‖translateStripSource P a p x‖ = ‖x‖ :=
  (nativeStripTranslateLp p a).norm_map x.val

theorem norm_translateStripSource_le (P : PlaneField) (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖translateStripSource P a p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by rw [norm_translateStripSource_apply,one_mul]

end JainFirst.Native.StripAnalysis
