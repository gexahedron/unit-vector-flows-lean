module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator

/-!
# Exact physical phase of a completed directional column

Start with one original weighted state and its actual physical value field.
Apply the existing directional multiplier, longitudinal translation, genuine
plane-preserving fibre patch and smooth weight gauge. The resulting state is
in the original target trace source. Its physical phase is computed exactly,
including the square-root factor contributed by the smooth weight gauge.

The statements are independent of the target geometry. They preserve the
supplied weighted state, physical field and patch. The application to an
autonomous translation requires its original physical jet identity; neither
that geometric identification nor a small equation defect is inferred here.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

/-- The literal original state, multiplied by the directional exponential.
The source trace planes are unchanged. -/
def physicalDirectionalSource (v : StripW1p δ P 4) (α : ℝ) (hα : |α| ≤ δ) :
    StripW1p 0 P 4 :=
  stripDirectionalSource δ 0 α (by simpa only [sub_zero] using hα) P 4 v

/-- The actual directional, translation, fibre-patch and smooth-gauge
operations, with the original positive-weight target completion. -/
def physicalPatchedColumn (v : StripW1p δ P 4) (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) : StripW1p δ Q 4 :=
  stripWeightGauge 0 δ Q 4
    (nativeFibrePatch 4 a b (physicalDirectionalSource v α hα))

/-- Bound the actual completed column through the original state and
the operator norm of the supplied trace-preserving fibre patch. The
longitudinal shift contributes no additional norm factor. -/
theorem norm_physicalPatchedColumn_le (v : StripW1p δ P 4)
    (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    ‖physicalPatchedColumn v a α hα b‖ ≤
      (Real.exp |δ| * (1 + |δ|)) *
        (‖b.sourceMap 0 4‖ * ((1 + |α|) * ‖v‖)) := by
  let d := physicalDirectionalSource v α hα
  let G := stripWeightGauge 0 δ Q 4
  have ha : |α| ≤ δ - 0 := by simpa only [sub_zero] using hα
  have hd : ‖d‖ ≤ (1 + |α|) * ‖v‖ :=
    ((stripDirectionalSource δ 0 α ha P 4).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (norm_stripDirectionalSource_le δ 0 α ha P 4) (norm_nonneg _))
  have hb : ‖nativeFibrePatch 4 a b d‖ ≤
      ‖b.sourceMap 0 4‖ * ((1 + |α|) * ‖v‖) :=
    ((nativeFibrePatch 4 a b).le_opNorm d).trans
      (mul_le_mul (norm_nativeFibrePatch_le 4 a b) hd
        (norm_nonneg _) (ContinuousLinearMap.opNorm_nonneg (b.sourceMap 0 4)))
  have hG : ‖G.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1 + |δ|) := by
    simpa only [zero_sub, abs_neg] using norm_stripWeightGauge_le 0 δ Q 4
  exact (G.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul hG hb (norm_nonneg _) (by positivity))

/-- Read the same supplied physical field after the exact directional
multiplier. Only the original value-slot identity is required. -/
theorem physicalDirectionalSource_value_ae (v : StripW1p δ P 4)
    (ξ : Point → E)
    (hξ : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (α : ℝ) (hα : |α| ≤ δ) :
    (fun z ↦ ((physicalDirectionalSource v α hα).val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (α * z.1) • ξ z := by
  have ha : |α| ≤ δ - 0 := by simpa only [sub_zero] using hα
  filter_upwards [stripDirectionalSource_ae δ 0 α ha P 4 v, hξ] with z hz hv
  have hh := congrArg (fun j : E × E × E ↦ j.1) hz
  change ((physicalDirectionalSource v α hα).val z).1 =
    stripDirectionalRatio δ 0 α z • (v.val z).1 at hh
  rw [hh, hv, smul_smul]
  congr 1
  rw [stripDirectionalRatio, ← Real.exp_add]
  congr 1
  ring

/-- Exact raw value of the completed patched column. Both moving trace
spaces and the original smooth weight gauge occur literally. -/
theorem physicalPatchedColumn_value_ae (v : StripW1p δ P 4)
    (ξ : Point → E)
    (hξ : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    (fun z ↦ ((physicalPatchedColumn v a α hα b).val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) •
        b.toFun z (Real.exp (α * (z.1 + a)) • ξ (z + (a, 0))) := by
  let d := physicalDirectionalSource v α hα
  let w := translateStripSource P a 4 d
  let u₀ := b.sourceMap 0 4 w
  let u := stripWeightGauge 0 δ Q 4 u₀
  change (fun z ↦ (u.val z).1) =ᵐ[ν] _
  filter_upwards [stripWeightGauge_ae 0 δ Q 4 u₀,
    b.sourceMap_value_ae 0 4 w,
    stripGrowingValueL_ae 0 Q 4 u₀,
    stripGrowingValueL_ae 0 (shiftedStripPlanes P a) 4 w,
    translateStripSource_ae P a 4 d,
    (measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      (physicalDirectionalSource_value_ae v ξ hξ α hα)]
      with z hu hb h₀ h₁ hw hv
  have hU := congrArg Prod.fst hu
  have hW := congrArg Prod.fst hw
  change (u.val z).1 =
    Real.exp ((0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) • (u₀.val z).1 at hU
  change (w.val z).1 = (d.val (z + (a, 0))).1 at hW
  change (d.val (z + (a, 0))).1 = _ at hv
  simp only [Function.comp_apply, Prod.fst_add] at hv
  rw [h₀, h₁] at hb
  rw [hU, hb, hW, hv]
  rw [show (0 - δ) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|) =
    δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)) by ring]

/-- The true scaled physical phase is the original compact moment with
its explicit smooth-gauge factor. The supplied fibre patch agrees with
the exact comparison frame on the support of the same original test. -/
theorem scaled_phase_physicalPatchedColumn (v : StripW1p δ P 4)
    (ξ : Point → E)
    (hξ : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest E) (a α : ℝ) (hα : |α| ≤ δ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hPlateau : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e
        (physicalPatchedColumn v a α hα b) =
      ∫ w, (K.cutoff w * K.covector (ξ w)) *
        Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := physicalPatchedColumn v a α hα b
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector (ξ w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [physicalPatchedColumn_value_ae v ξ hξ a α hα b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let W := ξ (z + (a, 0))
    have hField : e ((u.val z).1) = γ • (η • W) := by
      rw [hz, hPlateau z hs]
      change e (γ • e.symm (η • W)) = γ • (η • W)
      rw [map_smul, e.apply_symm_apply]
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

/-- An actual patch which vanishes on another phase's support has
exactly zero response to that phase, in the same weighted source. -/
theorem physicalPatchedColumn_cross_phase_zero (v : StripW1p δ P 4)
    (ξ : Point → E)
    (hξ : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest E) (a a' α : ℝ) (hα : |α| ≤ δ)
    (e : E ≃L[ℝ] E) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a', 0) ∈ tsupport K.cutoff → b.toFun z = 0) :
    K.sourceFunctional hδ a' e (physicalPatchedColumn v a α hα b) = 0 := by
  let u := physicalPatchedColumn v a α hα b
  change K.ambientFunctional δ hδ a' e u.val = 0
  rw [K.ambientFunctional_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a', 0)) *
      (Real.exp (-δ * |z.1|) * K.covector (e ((u.val z).1)))) =ᵐ[ν]
      (0 : Point → ℝ) := by
    filter_upwards [physicalPatchedColumn_value_ae v ξ hξ a α hα b] with z hz
    change (u.val z).1 = _ at hz
    by_cases hs : z + (a', 0) ∈ tsupport K.cutoff
    · simp [hz, hDisjoint z hs]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  exact (integral_congr_ae hEq).trans (integral_zero' _ _)

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
