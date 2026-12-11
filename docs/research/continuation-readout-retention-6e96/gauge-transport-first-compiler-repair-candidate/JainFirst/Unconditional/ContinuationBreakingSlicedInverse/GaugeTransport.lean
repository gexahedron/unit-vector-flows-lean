module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Native.BlockF2WeightGauge

/-!
# Exact transport of the retained component cuts to the original weight

Uncompiled research candidate. The original source and target gauges transport
both partitions and both commutators. Component operators, inverses and planes
are unchanged. No weighted source translation is assumed to be an isometry.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section General

variable {ι X X₀ Y Y₀ : Type} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  {localSource localTarget : ι → Type}
  [∀ i, NormedAddCommGroup (localSource i)] [∀ i, NormedSpace ℝ (localSource i)]
  [∀ i, NormedAddCommGroup (localTarget i)] [∀ i, NormedSpace ℝ (localTarget i)]

/-- Exact conjugacy transports the actual source and target partitions.
The forward and reverse defects retain their different gauge factors. -/
theorem component_cuts_gauge_transport
    (D : X →L[ℝ] Y) (D₀ : X₀ →L[ℝ] Y₀)
    (G : X ≃L[ℝ] X₀) (T : Y ≃L[ℝ] Y₀)
    (hGauge : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp D)
    (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut₀ : ∀ i, X₀ →L[ℝ] localSource i)
    (put₀ : ∀ i, localSource i →L[ℝ] X₀)
    (targetCut₀ : ∀ i, Y₀ →L[ℝ] localTarget i)
    (targetPut₀ : ∀ i, localTarget i →L[ℝ] Y₀)
    (hSource : (∑ i, (put₀ i).comp (cut₀ i)) = ContinuousLinearMap.id ℝ X₀)
    (hTarget : (∑ i, (targetPut₀ i).comp (targetCut₀ i)) =
      ContinuousLinearMap.id ℝ Y₀) :
    let cut := fun i ↦ (cut₀ i).comp G.toContinuousLinearMap
    let put := fun i ↦ G.symm.toContinuousLinearMap.comp (put₀ i)
    let targetCut := fun i ↦ (targetCut₀ i).comp T.toContinuousLinearMap
    let targetPut := fun i ↦ T.symm.toContinuousLinearMap.comp (targetPut₀ i)
    (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X ∧
    (∑ i, (targetPut i).comp (targetCut i)) = ContinuousLinearMap.id ℝ Y ∧
    ∀ i,
      D.comp (put i) - (targetPut i).comp (localD i) =
        T.symm.toContinuousLinearMap.comp
          (D₀.comp (put₀ i) - (targetPut₀ i).comp (localD i)) ∧
      (localD i).comp (cut i) - (targetCut i).comp D =
        ((localD i).comp (cut₀ i) - (targetCut₀ i).comp D₀).comp
          G.toContinuousLinearMap := by
  have hOperator (x : X₀) : D (G.symm x) = T.symm (D₀ x) := by
    apply T.injective
    have h := DFunLike.congr_fun hGauge (G.symm x)
    change D₀ (G (G.symm x)) = T (D (G.symm x)) at h
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm
  refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · apply ContinuousLinearMap.ext
    intro x
    have h := congrArg G.symm (DFunLike.congr_fun hSource (G x))
    simpa only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sum,
      ContinuousLinearEquiv.symm_apply_apply] using h
  · apply ContinuousLinearMap.ext
    intro y
    have h := congrArg T.symm (DFunLike.congr_fun hTarget (T y))
    simpa only [sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, map_sum,
      ContinuousLinearEquiv.symm_apply_apply] using h
  · apply ContinuousLinearMap.ext
    intro x
    change D (G.symm (put₀ i x)) - T.symm (targetPut₀ i (localD i x)) =
      T.symm (D₀ (put₀ i x) - targetPut₀ i (localD i x))
    rw [hOperator, map_sub]
  · apply ContinuousLinearMap.ext
    intro x
    have h := DFunLike.congr_fun hGauge x
    change D₀ (G x) = T (D x) at h
    change localD i (cut₀ i (G x)) - targetCut₀ i (T (D x)) =
      localD i (cut₀ i (G x)) - targetCut₀ i (D₀ (G x))
    rw [h]

end General

section Native

variable {ι V : Type} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {localSource localTarget : ι → Type}
  [∀ i, NormedAddCommGroup (localSource i)] [∀ i, NormedSpace ℝ (localSource i)]
  [∀ i, NormedAddCommGroup (localTarget i)] [∀ i, NormedSpace ℝ (localTarget i)]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν

/-- The exact source and target gauges have bounds depending only on the
original fixed weight. These bounds apply in both directions. -/
theorem native_component_cut_gauge_norms
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) :
    let G := stripWeightGauge δ 0 P p
    let T := stripWeightTargetGauge (V := V) δ p
    ‖G.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) ∧
    ‖G.symm.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) ∧
    ‖T.toContinuousLinearMap‖ ≤ Real.exp |δ| ∧
    ‖T.symm.toContinuousLinearMap‖ ≤ Real.exp |δ| := by
  have hSourceInverse :
      (stripWeightGauge δ 0 P p).symm.toContinuousLinearMap =
        (stripWeightGauge 0 δ P p).toContinuousLinearMap := by
    simp only [stripWeightGauge, ContinuousLinearEquiv.symm_equivOfInverse,
      ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
  have hTargetInverse :
      (stripWeightTargetGauge (V := V) δ p).symm.toContinuousLinearMap =
        (stripWeightTargetGauge (V := V) (-δ) p).toContinuousLinearMap := by
    simp only [stripWeightTargetGauge, ContinuousLinearEquiv.symm_equivOfInverse,
      ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using norm_stripWeightGauge_le δ 0 P p
  · rw [hSourceInverse]
    simpa only [zero_sub, abs_neg] using norm_stripWeightGauge_le 0 δ P p
  · exact norm_stripWeightTargetGauge_le δ p
  · rw [hTargetInverse]
    simpa only [abs_neg] using norm_stripWeightTargetGauge_le (-δ) p

/-- The same selected weight and the actual complete strip symbol transport
the component cuts to the original source. Both completed partitions survive.
The forward error gains the inverse target gauge; the reverse error gains the
source gauge. No component symbol, local inverse, plane or weight is selected
again during this transport. -/
theorem native_component_cuts_smoothWeightGauge_transport
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol) (δ : ℝ)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0, v, 0) = v)
    (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut₀ : ∀ i, StripW1p 0 P p →L[ℝ] localSource i)
    (put₀ : ∀ i, localSource i →L[ℝ] StripW1p 0 P p)
    (targetCut₀ : ∀ i, StripLp (E := V) p →L[ℝ] localTarget i)
    (targetPut₀ : ∀ i, localTarget i →L[ℝ] StripLp (E := V) p)
    (hSource : (∑ i, (put₀ i).comp (cut₀ i)) =
      ContinuousLinearMap.id ℝ (StripW1p 0 P p))
    (hTarget : (∑ i, (targetPut₀ i).comp (targetCut₀ i)) =
      ContinuousLinearMap.id ℝ (StripLp (E := V) p)) :
    let G := stripWeightGauge δ 0 P p
    let T := stripWeightTargetGauge (V := V) δ p
    let D := stripJetOperator δ P p A
    let D₀ := stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)
    let cut := fun i ↦ (cut₀ i).comp G.toContinuousLinearMap
    let put := fun i ↦ G.symm.toContinuousLinearMap.comp (put₀ i)
    let targetCut := fun i ↦ (targetCut₀ i).comp T.toContinuousLinearMap
    let targetPut := fun i ↦ T.symm.toContinuousLinearMap.comp (targetPut₀ i)
    (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ (StripW1p δ P p) ∧
    (∑ i, (targetPut i).comp (targetCut i)) =
      ContinuousLinearMap.id ℝ (StripLp (E := V) p) ∧
    ∀ i,
      D.comp (put i) - (targetPut i).comp (localD i) =
        T.symm.toContinuousLinearMap.comp
          (D₀.comp (put₀ i) - (targetPut₀ i).comp (localD i)) ∧
      (localD i).comp (cut i) - (targetCut i).comp D =
        ((localD i).comp (cut₀ i) - (targetCut₀ i).comp D₀).comp
          G.toContinuousLinearMap ∧
      ‖D.comp (put i) - (targetPut i).comp (localD i)‖ ≤
        Real.exp |δ| * ‖D₀.comp (put₀ i) - (targetPut₀ i).comp (localD i)‖ ∧
      ‖(localD i).comp (cut i) - (targetCut i).comp D‖ ≤
        ‖(localD i).comp (cut₀ i) - (targetCut₀ i).comp D₀‖ *
          (Real.exp |δ| * (1 + |δ|)) := by
  let G := stripWeightGauge δ 0 P p
  let T := stripWeightTargetGauge (V := V) δ p
  let D := stripJetOperator δ P p A
  let D₀ := stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)
  have hGauge : D₀.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp D :=
    stripJetOperator_smoothWeightSplice_gauge P p A δ hA
  obtain ⟨hSource', hTarget', hDefects⟩ :=
    component_cuts_gauge_transport D D₀ G T hGauge localD cut₀ put₀
      targetCut₀ targetPut₀ hSource hTarget
  obtain ⟨hG, _hGinv, _hT, hTinv⟩ := native_component_cut_gauge_norms P p δ
  refine ⟨hSource', hTarget', fun i ↦ ?_⟩
  obtain ⟨hForward, hReverse⟩ := hDefects i
  refine ⟨hForward, hReverse, ?_, ?_⟩
  · rw [hForward]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hTinv (norm_nonneg _))
  · rw [hReverse]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hG (norm_nonneg _))

end Native

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
