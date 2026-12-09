module

public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! Cutting whole-strip variations uses the actual reverse translation
and the same nonlinear tube's linear trace maps. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "PField" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private theorem shiftedStripPlanes_cancel (P : PField) (a : ℝ) :
    shiftedStripPlanes (shiftedStripPlanes P a) (-a) = P := by
  funext side s
  simp [shiftedStripPlanes]

/-- Return from the shifted source to the original component, preserving
all three first-jet slots isometrically. -/
def untranslateStripSource (P : PField) (a : ℝ) : StripW1p 0 (shiftedStripPlanes P a) p →L[ℝ] StripW1p 0 P p :=
  (((nativeStripTranslateLp p (-a)).toLinearIsometry.toContinuousLinearMap).comp
    (StripW1p 0 (shiftedStripPlanes P a) p).subtypeL).codRestrict _ (fun x ↦ by
      have h := nativeStripTranslateLp_mem_source (shiftedStripPlanes P a) (-a) p x.property
      rwa [shiftedStripPlanes_cancel] at h)

theorem untranslateStripSource_ae (P : PField) (a : ℝ)
    (x : StripW1p 0 (shiftedStripPlanes P a) p) :
    (untranslateStripSource p P a x).val =ᵐ[ν] fun z ↦ x.val (z+(-a,0)) :=
  nativeStripTranslateLp_ae p (-a) x.val

@[simp] theorem norm_untranslateStripSource_apply (P : PField) (a : ℝ)
    (x : StripW1p 0 (shiftedStripPlanes P a) p) :
    ‖untranslateStripSource p P a x‖ = ‖x‖ := (nativeStripTranslateLp p (-a)).norm_map x.val

@[simp] theorem translate_untranslateStripSource (P : PField) (a : ℝ)
    (x : StripW1p 0 (shiftedStripPlanes P a) p) :
    translateStripSource P a p (untranslateStripSource p P a x) = x := by
  apply Subtype.ext
  exact nativeStripTranslateLp_neg_cancel p a x.val

/-- Cut the genuine state into the latter model's fixed native source. -/
@[expose] def nativeFibreSourceCut {P Q : PField} (a : ℝ)
    (C : StripFibreMap Q (shiftedStripPlanes P a)) : StripW1p 0 Q p →L[ℝ] StripW1p 0 P p :=
  (untranslateStripSource p P a).comp (C.sourceMap 0 p)

theorem nativeFibrePatch_comp_sourceCut {P Q : PField} (a : ℝ)
    (B : StripFibreMap (shiftedStripPlanes P a) Q) (C : StripFibreMap Q (shiftedStripPlanes P a)) :
    (nativeFibrePatch p a B).comp (nativeFibreSourceCut p a C) = (B.sourceMap 0 p).comp (C.sourceMap 0 p) := by
  apply ContinuousLinearMap.ext
  intro x
  change B.sourceMap 0 p (translateStripSource P a p (untranslateStripSource p P a (C.sourceMap 0 p x))) = _
  rw [translate_untranslateStripSource]
  rfl

/-- The reverse cut commutator is bounded by the literal full jet
symbol in the unweighted original norm. -/
theorem norm_nativeFibre_cutCommutator_le {P Q : PField} (a : ℝ)
    (C : StripFibreMap Q (shiftedStripPlanes P a)) (M N : Symbol) {ε : ℝ} (hε : 0 ≤ ε)
    (hSymbol : ∀ᵐ z ∂ν, ‖(N (z+(a,0))).comp (stripFibreJetField C.toFun z) -
      (C.toFun z).comp (M z)‖ ≤ ε) :
    ‖(stripJetOperator 0 P p N).comp (nativeFibreSourceCut p a C) -
      (nativeFibreCut p a C).comp (stripJetOperator 0 Q p M)‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  let w := C.sourceMap 0 p x
  let u := untranslateStripSource p P a w
  let y := stripJetOperator 0 P p N u
  let f := stripJetOperator 0 Q p M x
  let g := C.targetMap p f
  let g' := nativeStripTranslateLp p (-a) g
  let H := nativeStripTranslateLp (E := V) p a
  change ‖y-g'‖ ≤ ε*‖x.val‖
  rw [← H.norm_map (y-g'),map_sub,nativeStripTranslateLp_neg_cancel]
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f := H y - g) (g := x.val)
  have hUy : ∀ᵐ z ∂ν, u.val (z+(a,0)) = w.val z := by
    filter_upwards [(measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      (untranslateStripSource_ae p P a w)] with z h
    simp only [Function.comp_apply] at h
    rwa [add_assoc,show ((a,0) : Point)+(-a,0)=0 by ext <;> simp,add_zero] at h
  filter_upwards [Lp.coeFn_sub (H y) g,nativeStripTranslateLp_ae p a y,
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp (stripJetOperator_ae 0 P p N u),
    hUy,stripFibreFieldTransport_ae C.toFun C.smooth C.jetBound 0 Q (shiftedStripPlanes P a) C.mapsPlanes p x,
    C.targetMap_ae p f,stripJetOperator_ae 0 Q p M x,hSymbol] with z hsub hH hY hU hW hG hF hS
  change H y z = y (z+(a,0)) at hH
  simp only [Function.comp_apply] at hY
  change w.val z = stripFibreJetField C.toFun z (x.val z) at hW
  rw [hsub,Pi.sub_apply,hH,hY,hU,hW,hG,hF]
  exact (((N (z+(a,0))).comp (stripFibreJetField C.toFun z)-(C.toFun z).comp (M z)).le_opNorm
    (x.val z)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

end JainFirst.Native.StripAnalysis
