module

public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.StripGluingInverse
import all JainFirst.Native.StripAnalysis.FibrePartition

/-! Translate and splice actual raw jets with their two moving trace
conditions. The operator defect is bounded by its true product-rule symbol. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripFibreFieldTransport_ae stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Coefficient" => (Lp (Jet →L[ℝ] E) ∞ ν)

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "W[" P "]" => StripW1p 0 P p
local notation "Y" => StripLp (E := E) p

/-- Translate the component variation and then use the actual geometric
fibre map to put it in the glued moving trace planes. -/
@[expose] def nativeFibrePatch {P Q : Planes} (a : ℝ) (B : StripFibreMap (shiftedStripPlanes P a) Q) :
    W[P] →L[ℝ] W[Q] :=
  (B.sourceMap 0 p).comp (translateStripSource P a p)

/-- On the target the exact same displacement frame transports the
translated equation value. -/
@[expose] def nativeFibreMerge {P Q : Planes} (a : ℝ) (B : StripFibreMap (shiftedStripPlanes P a) Q) :
    Y →L[ℝ] Y :=
  (B.targetMap p).comp (nativeStripTranslateLp p a).toLinearIsometry.toContinuousLinearMap

/-- Read the glued equation in the component frame and translate back. -/
@[expose] def nativeFibreCut {P Q : Planes} (a : ℝ) (B : StripFibreMap Q (shiftedStripPlanes P a)) :
    Y →L[ℝ] Y :=
  (nativeStripTranslateLp p (-a)).toLinearIsometry.toContinuousLinearMap.comp (B.targetMap p)

theorem norm_nativeFibrePatch_le {P Q : Planes} (a : ℝ)
    (B : StripFibreMap (shiftedStripPlanes P a) Q) : ‖nativeFibrePatch p a B‖ ≤ ‖B.sourceMap 0 p‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_translateStripSource_le P a p))

theorem norm_nativeFibreCut_le {P Q : Planes} (a : ℝ)
    (B : StripFibreMap Q (shiftedStripPlanes P a)) : ‖nativeFibreCut p a B‖ ≤ ‖B.targetMap p‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_nativeStripTranslateLp_le p (-a)))

/-- The exact completed operator commutator is bounded by the pointwise
norm of the full translated jet symbol, including the derivative of the fibre map. -/
theorem norm_nativeFibre_spliceCommutator_le {P Q : Planes} (a : ℝ)
    (B : StripFibreMap (shiftedStripPlanes P a) Q) (M N : Coefficient) {ε : ℝ} (hε : 0 ≤ ε)
    (hSymbol : ∀ᵐ z ∂ν, ‖(M z).comp (stripFibreJetField B.toFun z) -
      (B.toFun z).comp (N (z + (a,0)))‖ ≤ ε) :
    ‖(stripJetOperator 0 Q p M).comp (nativeFibrePatch p a B) -
      (nativeFibreMerge p a B).comp (stripJetOperator 0 P p N)‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  let v := translateStripSource P a p x
  let u := B.sourceMap 0 p v
  let y := stripJetOperator 0 Q p M u
  let f := stripJetOperator 0 P p N x
  let f' := nativeStripTranslateLp p a f
  let g := B.targetMap p f'
  change ‖y - g‖ ≤ ε * ‖x‖
  rw [← norm_translateStripSource_apply P a p x]
  change ‖y - g‖ ≤ ε * ‖v.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f := y - g) (g := v.val)
  filter_upwards [Lp.coeFn_sub y g,stripJetOperator_ae 0 Q p M u,
    stripFibreFieldTransport_ae B.toFun B.smooth B.jetBound 0 (shiftedStripPlanes P a) Q B.mapsPlanes p v,
    B.targetMap_ae p f',nativeStripTranslateLp_ae p a f,
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp (stripJetOperator_ae 0 P p N x),
    translateStripSource_ae P a p x,hSymbol] with z hsub hY hU hG hF hN hV hS
  change y z = M z (u.val z) at hY
  have hU' : u.val z = stripFibreJetField B.toFun z (v.val z) := by
    unfold u StripFibreMap.sourceMap
    exact hU
  change v.val z = x.val (z + (a,0)) at hV
  simp only [Function.comp_apply] at hN
  rw [hsub,Pi.sub_apply,hY,hU',hG,hF,hN,← hV]
  exact (((M z).comp (stripFibreJetField B.toFun z) - (B.toFun z).comp (N (z + (a,0)))).le_opNorm
    (v.val z)).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

/-- Cutting and then merging cancels the two opposite shifts on the
actual geometric target. -/
theorem nativeFibreMerge_comp_cut {P Q : Planes} (a : ℝ)
    (B : StripFibreMap (shiftedStripPlanes P a) Q) (C : StripFibreMap Q (shiftedStripPlanes P a)) :
    (nativeFibreMerge p a B).comp (nativeFibreCut p a C) = (B.targetMap p).comp (C.targetMap p) := by
  apply ContinuousLinearMap.ext
  intro x
  change B.targetMap p (nativeStripTranslateLp p a (nativeStripTranslateLp p (-a) (C.targetMap p x))) = _
  rw [nativeStripTranslateLp_neg_cancel]
  rfl

variable [CompleteSpace E]

/-- With the actual target partition and two small completed geometric
commutators, the sum of the two native translated inverses gives a
quantitatively bounded true right inverse. -/
theorem exists_nativeFibreSplice_rightInverse {P₀ P₁ Q : Planes} (a₀ a₁ : ℝ)
    (B₀ : StripFibreMap (shiftedStripPlanes P₀ a₀) Q) (B₁ : StripFibreMap (shiftedStripPlanes P₁ a₁) Q)
    (C₀ : StripFibreMap Q (shiftedStripPlanes P₀ a₀)) (C₁ : StripFibreMap Q (shiftedStripPlanes P₁ a₁))
    (A A₀ A₁ : Coefficient) (I₀ : Y →L[ℝ] W[P₀]) (I₁ : Y →L[ℝ] W[P₁])
    (hI₀ : (stripJetOperator 0 P₀ p A₀).comp I₀ = ContinuousLinearMap.id ℝ Y)
    (hI₁ : (stripJetOperator 0 P₁ p A₁).comp I₁ = ContinuousLinearMap.id ℝ Y)
    (hPartition : ∀ᵐ z ∂ν, ∀ x : E, B₀.toFun z (C₀.toFun z x) + B₁.toFun z (C₁.toFun z x) = x)
    {ε₀ ε₁ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hLeft : ∀ᵐ z ∂ν, ‖(A z).comp (stripFibreJetField B₀.toFun z) -
      (B₀.toFun z).comp (A₀ (z + (a₀,0)))‖ ≤ ε₀)
    (hRight : ∀ᵐ z ∂ν, ‖(A z).comp (stripFibreJetField B₁.toFun z) -
      (B₁.toFun z).comp (A₁ (z + (a₁,0)))‖ ≤ ε₁)
    (hSmall : ε₀ * (‖I₀‖ * ‖C₀.targetMap p‖) + ε₁ * (‖I₁‖ * ‖C₁.targetMap p‖) ≤ 1/2) :
    ∃ I : Y →L[ℝ] W[Q], (stripJetOperator 0 Q p A).comp I = ContinuousLinearMap.id ℝ Y ∧
      ‖I‖ ≤ 2 * (‖B₀.sourceMap 0 p‖ * (‖I₀‖ * ‖C₀.targetMap p‖) +
        ‖B₁.sourceMap 0 p‖ * (‖I₁‖ * ‖C₁.targetMap p‖)) := by
  let D := stripJetOperator 0 Q p A
  let P₀' := nativeFibrePatch p a₀ B₀
  let P₁' := nativeFibrePatch p a₁ B₁
  let M₀ := nativeFibreMerge p a₀ B₀
  let M₁ := nativeFibreMerge p a₁ B₁
  let C₀' := nativeFibreCut p a₀ C₀
  let C₁' := nativeFibreCut p a₁ C₁
  let E₀ := D.comp P₀' - M₀.comp (stripJetOperator 0 P₀ p A₀)
  let E₁ := D.comp P₁' - M₁.comp (stripJetOperator 0 P₁ p A₁)
  let S := P₀'.comp (I₀.comp C₀') + P₁'.comp (I₁.comp C₁')
  have hPC : M₀.comp C₀' + M₁.comp C₁' = ContinuousLinearMap.id ℝ Y := by
    rw [nativeFibreMerge_comp_cut p a₀ B₀ C₀, nativeFibreMerge_comp_cut p a₁ B₁ C₁]
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (B₀.targetMap p (C₀.targetMap p u)) (B₁.targetMap p (C₁.targetMap p u)),
      B₀.targetMap_ae p (C₀.targetMap p u),C₀.targetMap_ae p u,
      B₁.targetMap_ae p (C₁.targetMap p u),C₁.targetMap_ae p u,hPartition]
      with z ha hb₀ hc₀ hb₁ hc₁ hp
    change (B₀.targetMap p (C₀.targetMap p u) + B₁.targetMap p (C₁.targetMap p u)) z = u z
    rw [ha,Pi.add_apply,hb₀,hc₀,hb₁,hc₁]
    exact hp _
  have hDef : D.comp S - ContinuousLinearMap.id ℝ Y = E₀.comp (I₀.comp C₀') + E₁.comp (I₁.comp C₁') := by
    have hm₀ : (M₀.comp (stripJetOperator 0 P₀ p A₀)).comp (I₀.comp C₀') = M₀.comp C₀' := by
      rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (stripJetOperator 0 P₀ p A₀),hI₀,
        ContinuousLinearMap.id_comp]
    have hm₁ : (M₁.comp (stripJetOperator 0 P₁ p A₁)).comp (I₁.comp C₁') = M₁.comp C₁' := by
      rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc (stripJetOperator 0 P₁ p A₁),hI₁,
        ContinuousLinearMap.id_comp]
    simp only [S,E₀,E₁,ContinuousLinearMap.comp_add,ContinuousLinearMap.sub_comp,hm₀,hm₁,
      ContinuousLinearMap.comp_assoc]
    rw [← hPC]
    abel
  have e₀ : ‖E₀‖ ≤ ε₀ := norm_nativeFibre_spliceCommutator_le p a₀ B₀ A A₀ hε₀ hLeft
  have e₁ : ‖E₁‖ ≤ ε₁ := norm_nativeFibre_spliceCommutator_le p a₁ B₁ A A₁ hε₁ hRight
  have c₀ : ‖I₀.comp C₀'‖ ≤ ‖I₀‖ * ‖C₀.targetMap p‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact norm_nativeFibreCut_le p a₀ C₀)
  have c₁ : ‖I₁.comp C₁'‖ ≤ ‖I₁‖ * ‖C₁.targetMap p‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact norm_nativeFibreCut_le p a₁ C₁)
  have hE : ‖D.comp S - ContinuousLinearMap.id ℝ Y‖ ≤ 1/2 := by
    rw [hDef]
    calc
      _ ≤ ‖E₀‖ * ‖I₀.comp C₀'‖ + ‖E₁‖ * ‖I₁.comp C₁'‖ :=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ ε₀ * (‖I₀‖ * ‖C₀.targetMap p‖) + ε₁ * (‖I₁‖ * ‖C₁.targetMap p‖) :=
        add_le_add (mul_le_mul e₀ c₀ (norm_nonneg (I₀.comp C₀')) hε₀)
          (mul_le_mul e₁ c₁ (norm_nonneg (I₁.comp C₁')) hε₁)
      _ ≤ 1/2 := hSmall
  obtain ⟨I,hI,hN⟩ := StripGluing.exists_rightInverse_of_approx_half D S hE
  refine ⟨I,hI,hN.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
    (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
  exact add_le_add (mul_le_mul (norm_nativeFibrePatch_le p a₀ B₀) c₀
      (norm_nonneg (I₀.comp C₀')) (norm_nonneg (B₀.sourceMap 0 p)))
    (mul_le_mul (norm_nativeFibrePatch_le p a₁ B₁) c₁
      (norm_nonneg (I₁.comp C₁')) (norm_nonneg (B₁.sourceMap 0 p)))

end JainFirst.Native.StripAnalysis
