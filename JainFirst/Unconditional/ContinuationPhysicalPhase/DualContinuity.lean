module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesIndependence
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Dual-norm continuity of the physical phase with a varying fibre alignment

The actual compact test is translated in its conjugate Lp space. The
finite-dimensional fibre alignment is allowed to vary continuously in
operator norm. Lifting its varying covector to the raw weighted jet space
uses `ContinuousLinearMap.compLpL₂`, so the conclusion is continuity in the
norm of continuous linear functionals, rather than only pointwise
continuity on individual states.

Pullback uses the supplied original weighted source gauges and the original
`InteriorPhaseTest.sourceFunctional`. The literal-twist corollary writes the
exact defining expression of `literalPhaseFunctional`; no functional is
redefined or replaced. The continuity of the geometric alignment is an explicit hypothesis of this
analytic helper; a geometric consumer must prove it for its actual retained
family.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.Gluing
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "qDual" => ENNReal.ofReal (4 / 3)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "RawModel" => (E × E × E)
local notation "Raw" => Lp RawModel 4 ν

/-- The actual weighted raw-jet reader depends continuously in operator
norm on the model covector. The growing weight is unchanged. -/
theorem continuous_scalarRawRead_covector (δ : ℝ) (hδ : 0 ≤ δ) :
    Continuous (scalarRawRead (E := E) δ hδ) := by
  let lift : (RawModel →L[ℝ] ℝ) →L[ℝ] Raw →L[ℝ] Lp ℝ 4 ν :=
    (ContinuousLinearMap.id ℝ (RawModel →L[ℝ] ℝ)).compLpL₂ 4 ν
  have hcov : Continuous (fun ℓ : E →L[ℝ] ℝ ↦
      ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))) :=
    continuous_id.clm_comp continuous_const
  have hlift : Continuous (fun ℓ : E →L[ℝ] ℝ ↦
      (ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν) := by
    refine (lift.continuous.comp hcov).congr ?_
    intro ℓ
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hunweight : Continuous (fun _ : E →L[ℝ] ℝ ↦
      Lp.operatorMultiplication 4 (scalarUnweightCoefficient δ hδ)) :=
    continuous_const
  exact hunweight.clm_comp hlift

/-- Joint variation of the shift and actual fibre alignment gives
dual-norm continuity of the literal ambient phase reader. -/
theorem continuous_ambientFunctional_variableFrame
    {A : Type} [TopologicalSpace A]
    (K : InteriorPhaseTest E) (δ : ℝ) (hδ : 0 ≤ δ)
    (shift : A → ℝ) (hshift : Continuous shift)
    (e : A → E ≃L[ℝ] E)
    (he : Continuous (fun a ↦ (e a).toContinuousLinearMap)) :
    Continuous (fun a ↦ K.ambientFunctional δ hδ (shift a) (e a)) := by
  have htest : Continuous K.shiftedTest :=
    continuous_nativeStripTranslateLp (by simp : qDual ≠ ⊤) _
  have hcov : Continuous (fun a ↦ K.covector.comp (e a).toContinuousLinearMap) :=
    continuous_const.clm_comp he
  have hread := (continuous_scalarRawRead_covector (E := E) δ hδ).comp hcov
  let pair : Lp ℝ qDual ν →L[ℝ] Lp ℝ 4 ν →L[ℝ] ℝ :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  have hpair : Continuous (fun a ↦ pair (K.shiftedTest (shift a))) :=
    pair.continuous.comp (htest.comp hshift)
  exact hpair.clm_comp hread

/-- Restrict to the literal moving trace source and pull back by the
same supplied weighted source gauge. This is continuity in the dual of
the original fixed source at the base parameter. -/
theorem continuous_pulled_sourceFunctional_variableFrame
    {A : Type} [TopologicalSpace A] [CompleteSpace E]
    {planes : A → Bool → ℝ → Submodule ℝ E} {a₀ : A}
    (G : ContinuousWeightedSourceGaugeFamily planes a₀)
    (K : InteriorPhaseTest E) (δ : ℝ) (hδ : 0 ≤ δ)
    (shift : G.neighborhood → ℝ) (hshift : Continuous shift)
    (e : G.neighborhood → E ≃L[ℝ] E)
    (he : Continuous (fun a ↦ (e a).toContinuousLinearMap)) :
    Continuous (fun a : G.neighborhood ↦
      (K.sourceFunctional (planes := planes a.val) hδ (shift a) (e a)).comp
        ((G.gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap) := by
  have h := (continuous_ambientFunctional_variableFrame K δ hδ shift hshift e he).clm_comp
    (G.continuous_sourceEquiv_reader δ hδ 4)
  exact h.congr fun a ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- The same result for the literal original-source phase convention.
The geometric consumer supplies continuity of its actual inverse twist. -/
theorem continuous_pulled_literalPhaseFunctional_variableTwist
    {A : Type} [TopologicalSpace A] [CompleteSpace E]
    {planes : A → Bool → ℝ → Submodule ℝ E} {a₀ : A}
    (G : ContinuousWeightedSourceGaugeFamily planes a₀)
    (K : InteriorPhaseTest E) (δ : ℝ) (hδ : 0 ≤ δ)
    (shift : G.neighborhood → ℝ) (hshift : Continuous shift)
    (Θ : G.neighborhood → E ≃ₗᵢ[ℝ] E)
    (hΘ : Continuous (fun a ↦
      (Θ a).symm.toContinuousLinearEquiv.toContinuousLinearMap)) :
    Continuous (fun a : G.neighborhood ↦
      (K.sourceFunctional (planes := planes a.val) hδ (shift a)
        (Θ a).symm.toContinuousLinearEquiv).comp
        ((G.gauge a).sourceEquiv δ hδ 4).toContinuousLinearMap) :=
  continuous_pulled_sourceFunctional_variableFrame G K δ hδ shift hshift
    (fun a ↦ (Θ a).symm.toContinuousLinearEquiv) hΘ

end JainFirst.Unconditional.ContinuationPhysicalPhase
