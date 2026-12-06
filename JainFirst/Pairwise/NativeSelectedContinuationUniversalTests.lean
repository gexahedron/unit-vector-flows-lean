module

public import JainFirst.Native.StripAnalysis.WeightedComplexTests
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripComplexRealization

/-!
# Interior tests for the original continuation state derivative

The physical readout of the retained continuation section determines its action
on every compact interior test in the same weighted source completion. The
target change to complex strip coordinates is the existing Lebesgue isometry;
the tube, weight, curved trace planes and original state derivative are retained.

This file proves the test-realization and target-transport inputs of universal
surjectivity. It does not assume test lifts, Fredholmness or surjectivity.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Floer NativeInterface.V2 Native.StripAnalysis UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict (Ω : Set ℂ) : Measure ℂ)
local notation "ρ" => Complex.equivRealProdCLM

section TargetTransport

variable {V X P : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The native target isometry preserves a supplied physical readout exactly
under the original real-to-complex source coordinates. -/
theorem nativeComplex_readout (a : StripLp (E := V) p) {f : Point → V}
    (ha : a =ᵐ[μ] f) :
    nativeComplexStripLpEquiv p a =ᵐ[ν] fun z ↦ f (ρ z) := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd ν μ := by
    change MeasurePreserving Complex.measurableEquivRealProd
      ((volume : Measure ℂ).restrict (Complex.measurableEquivRealProd ⁻¹' Floer.openStrip)) μ
    exact stripRealProd_measurePreserving
  filter_upwards [nativeComplexStripLpEquiv_ae p a,
    hmp.quasiMeasurePreserving.ae_eq_comp ha] with z h₀ h₁
  exact h₀.trans h₁

/-- Surjectivity in the complex-coordinate equation target implies
surjectivity of the very same state-plus-parameter derivative in its original
native target. Neither source factor is changed. -/
theorem surjective_coprod_of_complexTarget
    (L : X →L[ℝ] StripLp (E := V) p)
    (B : P →L[ℝ] StripLp (E := V) p)
    (h : Surjective
      (((nativeComplexStripLpEquiv (V := V) p).toLinearIsometry.toContinuousLinearMap.comp L).coprod
        ((nativeComplexStripLpEquiv (V := V) p).toLinearIsometry.toContinuousLinearMap.comp B))) :
    Surjective (L.coprod B) := by
  intro y
  obtain ⟨x, hx⟩ := h (nativeComplexStripLpEquiv p y)
  refine ⟨x, (nativeComplexStripLpEquiv p).injective ?_⟩
  simpa only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    map_add] using hx

end TargetTransport

section StateTests

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance nativeContinuationUniversalTestsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every classical interior test is realized by an element of the original
weighted state completion. The coefficients are exactly the principal and
zeroth derivative of the same continuation residual in the same physical tube,
as exported by the native continuation section construction. -/
theorem nativeContinuationState_interiorTest
    (S : SpatialStripTube I (M := M) δ planes) (D : ContinuationData form)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (hL : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + S.continuationPrincipalInFrame D w 0 (b.val w).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame D w) 0 (b.val w).1)
    (φ : 𝓓(Ω, E)) :
    ∃ b : StripW1p δ planes 4,
      nativeComplexStripLpEquiv 4 (L b) =ᵐ[ν] fun z ↦
        Real.exp (δ * |z.re|) •
          (fderiv ℝ (φ : ℂ → E) z 1 +
            S.continuationPrincipalInFrame D (ρ z) 0
              (fderiv ℝ (φ : ℂ → E) z Complex.I) +
            fderiv ℝ (S.continuationZerothResidualInFrame D (ρ z)) 0 (φ z)) := by
  apply exists_nativeWeight_complexInteriorOperatorTest 4 δ planes (by norm_num) L
    (fun z ↦ S.continuationPrincipalInFrame D (ρ z) 0)
    (fun z ↦ fderiv ℝ (S.continuationZerothResidualInFrame D (ρ z)) 0)
  intro b
  filter_upwards [hL b] with w hw
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hw

end StateTests

end JainFirst.Pairwise.NativeSelectedContinuationUniversal
