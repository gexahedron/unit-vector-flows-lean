module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseOrbit
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePatchedProbe
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow

/-! Ordinary physical phase probes of the actual weighted patched
directional mode. The calibrated component has its ordinary original
physical translation field, related to the mode by its actual corner
alignment, rather than a fixed trine-model corner. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Native.StripAnalysis JainFirst.Native.Slice.Block
open TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Fibre : Type} [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre] [CompleteSpace Fibre]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ Fibre}
  (v : StripW1p 0 P 4) (rawTranslation : Point → Fibre) (α : ℝ)
  (hV : (fun z : Point ↦ (v.val z).1) =ᵐ[ν]
    fun z ↦ Real.exp (α * z.1) • rawTranslation z)

include hV in
/-- The original δ-jet readout of the translated directional kernel
vector, after its literal comparison-frame cutoff and the inverse of
the original smooth gauge. -/
theorem ordinaryPatched_mode_value_ae (a : ℝ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (v))
    (fun z ↦ (u.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) •
        b.toFun z (Real.exp (α * (z.1 + a)) •
          rawTranslation (z + (a, 0))) := by
  let w := translateStripSource P a 4 v
  let u₀ := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 u₀
  change (fun z ↦ (u.val z).1) =ᵐ[ν] _
  filter_upwards [stripWeightGauge_ae 0 δ Q 4 u₀,
    b.sourceMap_value_ae 0 4 w,
    stripGrowingValueL_ae 0 Q 4 u₀,
    stripGrowingValueL_ae 0 (shiftedStripPlanes P a) 4 w,
    translateStripSource_ae P a 4 v,
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      hV] with z hu hb h₀ h₁ hw hv
  have hU := congrArg Prod.fst hu
  have hW := congrArg Prod.fst hw
  change (u.val z).1 =
    Real.exp ((0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) • (u₀.val z).1 at hU
  change (w.val z).1 = (v.val (z + (a, 0))).1 at hW
  change (v.val (z + (a, 0))).1 = _ at hv
  simp only [Function.comp_apply, Prod.fst_add] at hv
  rw [h₀, h₁] at hb
  rw [hU, hb, hW, hv]
  rw [show (0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|) =
    δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)) by ring]

include hV in
/-- Every part of the plateau test is read through the same retained
alignment, so the scaled phase of the patched directional orbit is
its original compact moment with one explicit smooth-gauge factor. -/
theorem scaled_phase_of_ordinaryPatched_mode (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest Fibre) (a : ℝ)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (phaseTranslation : Point → Fibre)
    (hPlateau : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      e (b.toFun z (rawTranslation (z + (a, 0)))) = phaseTranslation (z + (a, 0))) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (v))
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e u =
      ∫ w, (K.cutoff w * K.covector (phaseTranslation w)) *
        Real.exp (δ * |a| -
          δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (v))
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector (phaseTranslation w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [ordinaryPatched_mode_value_ae v rawTranslation α hV a b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let W := phaseTranslation (z + (a, 0))
    have hField : e ((u.val z).1) = γ • (η • W) := by
      rw [hz]
      change e (γ • b.toFun z (η • rawTranslation (z + (a, 0)))) = γ • (η • W)
      rw [map_smul,map_smul,map_smul,hPlateau z hs]
    rw [hField]
    simp only [map_smul, smul_eq_mul]
    dsimp only [g, γ, η, W, Prod.fst_add]
    rw [add_sub_cancel_right]
    have hExp :
        Real.exp (δ * |a| - δ * Real.sqrt (z.1 ^ 2 + 1) + α * (z.1 + a)) =
          Real.exp (δ * |a|) * Real.exp (-δ * |z.1|) *
            Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) *
            Real.exp (α * (z.1 + a)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    ring
  · have hZero : K.cutoff (z + (a, 0)) = 0 := image_eq_zero_of_notMem_tsupport hs
    simp [g, hZero]

include hV in
/-- At the opposite component's physical support, the original
source cutoff vanishes, and hence so does the exact crossed phase. -/
theorem crossed_phase_of_ordinaryPatched_mode_zero (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest Fibre) (a a' : ℝ)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a', 0) ∈ tsupport K.cutoff → b.toFun z = 0) :
    K.sourceFunctional hδ a' e
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 a b (v))) = 0 := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (v))
  change K.ambientFunctional δ hδ a' e u.val = 0
  rw [K.ambientFunctional_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a', 0)) *
      (Real.exp (-δ * |z.1|) * K.covector (e ((u.val z).1)))) =ᵐ[ν] (0 : Point → ℝ) := by
    filter_upwards [ordinaryPatched_mode_value_ae v rawTranslation α hV a b] with z hz
    change (u.val z).1 = _ at hz
    by_cases hs : z + (a', 0) ∈ tsupport K.cutoff
    · simp [hz, hDisjoint z hs]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  exact (integral_congr_ae hEq).trans (integral_zero' _ _)


end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.scaled_phase_of_ordinaryPatched_mode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.scaled_phase_of_ordinaryPatched_mode
