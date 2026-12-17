module

public import JainFirst.Pairwise.NativeCylindricalSpliceMiddleInverse
import all JainFirst.Pairwise.NativeCylindricalSpliceMiddleDarbouxInverse
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights
import all JainFirst.Native.BlockF2WeightGauge

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
Preserve the inverse of the actual timed middle model before projecting
away its left-inverse identity. Both inverse equations and trivial kernel
refer to the same supplied chart, shift, symbol, and traces.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance cylindricalMiddleKernelFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section ActualMiddle

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M}

/-- The actual, supplied smooth-weight middle operator is a continuous
linear equivalence. The native physical inverse at δ is transported by
the actual Darboux derivative and the invertible smooth weight gauge, on
both sides of the operator identity. No choice of a second middle model or
right inverse enters the proof. -/
theorem cylindricalSpliceMiddle_isInvertible (A : StripData form)
    (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hx : x ∈ ψ.source) (hOrigin : ψ x = 0)
    (P : Bool → Submodule ℝ E) (B : Bool → Submodule ℝ V)
    (hTrace : ∀ b, B b = (P b).map (partialChartFrame ψ x hx).toLinearMap)
    (δ : ℝ) (S : Lp (Symbol E) ∞ ν)
    (hS : ∀ᵐ z ∂ν, ∀ v : Jet E, S z v = v.2.1 + familyEndWeightModel A x z.2 v.2.2)
    (hInv : (stripJetOperator δ (fun b _ ↦ P b) 4 S).IsInvertible)
    (middle : Lp (Symbol V) ∞ ν)
    (hMiddle : ∀ᵐ z ∂ν, ∀ v : Jet V, middle z v =
      v.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2, 0) v.2.2 -
        stripWeightLogDerivative δ z.1 • v.1) :
    (stripJetOperator 0 (fun b _ ↦ B b) 4 middle).IsInvertible := by
  have hPhysical : ∀ᵐ z ∂ν, ∀ v : Jet E,
      S z v = v.2.1 + cobordismFixedBoundary_physicalEndpointComplex A x z.2 v.2.2 := by
    simpa only [familyEndWeightModel,LinearMap.coe_toContinuousLinearMap'] using hS
  let e : E ≃L[ℝ] V := partialChartFrame ψ x hx
  let N := cobordismFixedBoundary_endWeightSymbolTransport e S
  let Qb : Bool → ℝ → Submodule ℝ V := fun b _ ↦ B b
  have hN : ∀ᵐ z ∂ν, ∀ v : Jet V,
      N z v = v.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2, 0) v.2.2 := by
    filter_upwards [hPhysical, cobordismFixedBoundary_endWeightSymbolTransport_ae e S] with z hPhys hMap
    intro v
    have h := hMap (e.symm v.1, e.symm v.2.1, e.symm v.2.2)
    change N z (e (e.symm v.1), e (e.symm v.2.1), e (e.symm v.2.2)) =
      e (S z (e.symm v.1, e.symm v.2.1, e.symm v.2.2)) at h
    simp only [e.apply_symm_apply] at h
    have hJ := darbouxEndComplex_apply_partialChartFrame A x ψ hx hOrigin z.2 (e.symm v.2.2)
    change cobordismFixedBoundary_endComplex A ψ (z.2, 0) (e (e.symm v.2.2)) =
      e (cobordismFixedBoundary_physicalEndpointComplex A x z.2 (e.symm v.2.2)) at hJ
    rw [e.apply_symm_apply] at hJ
    rw [h, hPhys, map_add, e.apply_symm_apply, ← hJ]
  have hQ : (fun b (_ : ℝ) ↦ (P b).map e.toLinearMap) = Qb := by
    funext b s
    exact (hTrace b).symm
  have hNInv : (stripJetOperator δ Qb 4 N).IsInvertible := by
    rw [← hQ]
    exact (cobordismFixedBoundary_endWeightTransport_isInvertible e (fun b _ ↦ P b) S δ).2 hInv
  have hLong : ∀ᵐ z ∂ν, ∀ v : V, N z (0, v, 0) = v := by
    filter_upwards [hN] with z hz v
    simp only [hz, map_zero, add_zero]
  have hMiddleEq : middle = stripSmoothWeightSpliceSymbol N δ := by
    apply Lp.ext
    filter_upwards [hMiddle, stripSmoothWeightSpliceSymbol_ae N δ, hN] with z hm hs hn
    exact ContinuousLinearMap.ext fun v ↦ by rw [hm, hs, hn]
  rw [hMiddleEq]
  exact smoothSplice_isInvertible_of_weighted Qb N δ hLong hNInv


end ActualMiddle

section Consequences

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- From the equivalence on the *literal* middle model, take one bounded
inverse and its two identities. In particular there is no middle kernel
direction for the reverse cutoff proof. -/
theorem cylindricalSpliceMiddle_inverse_and_trivialKernel
    (B : Bool → Submodule ℝ V) (middle : Lp (Symbol V) ∞ ν)
    (hInv : (stripJetOperator 0 (fun b _ ↦ B b) 4 middle).IsInvertible) :
    let P : Bool → ℝ → Submodule ℝ V := fun b _ ↦ B b
    let D := stripJetOperator 0 P 4 middle
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p 0 P 4,
      D.comp Q = ContinuousLinearMap.id ℝ _ ∧
      Q.comp D = ContinuousLinearMap.id ℝ _ ∧ D.ker = ⊥ := by
  let P : Bool → ℝ → Submodule ℝ V := fun b _ ↦ B b
  let D := stripJetOperator 0 P 4 middle
  obtain ⟨e, he⟩ := hInv
  have he' : e.toContinuousLinearMap = D := he
  refine ⟨e.symm.toContinuousLinearMap, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    change D (e.symm y) = y
    rw [← he']
    exact e.apply_symm_apply y
  · apply ContinuousLinearMap.ext
    intro x
    change e.symm (D x) = x
    rw [← he']
    exact e.symm_apply_apply x
  · change D.ker = ⊥
    rw [← he']
    exact LinearMap.ker_eq_bot.mpr e.injective

end Consequences

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.cylindricalSpliceMiddle_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cylindricalSpliceMiddle_isInvertible

/-- info: 'JainFirst.Pairwise.cylindricalSpliceMiddle_inverse_and_trivialKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.cylindricalSpliceMiddle_inverse_and_trivialKernel
