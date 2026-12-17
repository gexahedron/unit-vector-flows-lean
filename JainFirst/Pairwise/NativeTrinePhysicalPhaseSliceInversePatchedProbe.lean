module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseDirectionalOrbit
public import JainFirst.Native.BlockF2WeightGauge

/-! Exact phase readback of a physical directional kernel vector
patched into the original weighted source. The smooth gauge contributes
its literal square-root weight, so the two diagonal phase responses
are close to their original normalization, not assumed equal to it. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => TrineArcFibre
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q δ)

local notation "P" => trineSpatialPlanes L.representative.map L.transport
  (trineSpatialStripEdges L.representative)

variable {Q : Bool → ℝ → Submodule ℝ Fibre}

/-- The original δ-jet readout of the translated directional kernel
vector, after its literal comparison-frame cutoff and the inverse of
the original smooth gauge. -/
theorem patched_directionalOrbit_value_ae (a α : ℝ) (hα : |α| ≤ δ)
    (b : StripFibreMap (shiftedStripPlanes P a) Q) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (directionalOrbit L α hα))
    (fun z ↦ (u.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1))) •
        b.toFun z (Real.exp (α * (z.1 + a)) •
          trineSpatialNativeTranslationField L.representative L.transport (z + (a, 0))) := by
  let v := directionalOrbit L α hα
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
      (directionalOrbit_value_ae L α hα)] with z hu hb h₀ h₁ hw hv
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

/-- Every part of the plateau test is read through the same retained
alignment, so the scaled phase of the patched directional orbit is
its original compact moment with one explicit smooth-gauge factor. -/
theorem scaled_phase_of_patched_directionalOrbit (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest Fibre) (a α : ℝ) (hα : |α| ≤ δ)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hPlateau : ∀ z : Point, z + (a, 0) ∈ tsupport K.cutoff →
      b.toFun z = e.symm.toContinuousLinearMap) :
    let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (directionalOrbit L α hα))
    Real.exp (δ * |a|) * K.sourceFunctional hδ a e u =
      ∫ w, (K.cutoff w * K.covector
        (trineSpatialNativeTranslationField L.representative L.transport w)) *
        Real.exp (δ * |a| -
          δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1) ∂ν := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (directionalOrbit L α hα))
  change Real.exp (δ * |a|) * K.ambientFunctional δ hδ a e u.val = _
  rw [K.ambientFunctional_apply, ← integral_const_mul]
  let g : Point → ℝ := fun w ↦
    (K.cutoff w * K.covector
      (trineSpatialNativeTranslationField L.representative L.transport w)) *
      Real.exp (δ * |a| - δ * Real.sqrt ((w.1 - a) ^ 2 + 1) + α * w.1)
  have hemb : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
    (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
  refine Eq.trans ?_ ((measurePreserving_nativeStripShift a).integral_comp hemb g)
  apply integral_congr_ae
  filter_upwards [patched_directionalOrbit_value_ae L a α hα b] with z hz
  change (u.val z).1 = _ at hz
  by_cases hs : z + (a, 0) ∈ tsupport K.cutoff
  · let γ := Real.exp (δ * (|z.1| - Real.sqrt (z.1 ^ 2 + 1)))
    let η := Real.exp (α * (z.1 + a))
    let W := trineSpatialNativeTranslationField L.representative L.transport (z + (a, 0))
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

/-- At the opposite component's physical support, the original
source cutoff vanishes, and hence so does the exact crossed phase. -/
theorem crossed_phase_of_patched_directionalOrbit_zero (hδ : 0 ≤ δ)
    (K : InteriorPhaseTest Fibre) (a a' α : ℝ) (hα : |α| ≤ δ)
    (e : Fibre ≃L[ℝ] Fibre) (b : StripFibreMap (shiftedStripPlanes P a) Q)
    (hDisjoint : ∀ z : Point, z + (a', 0) ∈ tsupport K.cutoff → b.toFun z = 0) :
    K.sourceFunctional hδ a' e
      (stripWeightGauge 0 δ Q 4 (nativeFibrePatch 4 a b (directionalOrbit L α hα))) = 0 := by
  let u := stripWeightGauge 0 δ Q 4
      (nativeFibrePatch 4 a b (directionalOrbit L α hα))
  change K.ambientFunctional δ hδ a' e u.val = 0
  rw [K.ambientFunctional_apply]
  have hEq : (fun z : Point ↦ K.cutoff (z + (a', 0)) *
      (Real.exp (-δ * |z.1|) * K.covector (e ((u.val z).1)))) =ᵐ[ν] (0 : Point → ℝ) := by
    filter_upwards [patched_directionalOrbit_value_ae L a α hα b] with z hz
    change (u.val z).1 = _ at hz
    by_cases hs : z + (a', 0) ∈ tsupport K.cutoff
    · simp [hz, hDisjoint z hs]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  exact (integral_congr_ae hEq).trans (integral_zero' _ _)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
