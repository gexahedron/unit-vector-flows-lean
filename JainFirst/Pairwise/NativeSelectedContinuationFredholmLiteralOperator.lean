module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import JainFirst.Native.StripAnalysis.JetOperatorCore

/-! Identification of the exact fixed-state derivative of the original
section with the raw weighted CR operator used by the Fredholm proof.
No return to a fresh solution, chart, parameter or displacement. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

theorem ContinuationSectionCoefficients.exists_exactStateOperator
    {S : SpatialStripTube I (M := M) δ planes}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {a₀ : HilbertParameters}
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L) :
    ∃ M₀ : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ b : E × E × E, M₀ z b =
        b.2.1 + C.statePrincipal z b.2.2 + C.statePotential z b.1) ∧
      stripJetOperator δ planes 4 M₀ = L := by
  obtain ⟨B,C₀,_,_,hBound⟩ := C.exists_stateCoefficient_bound
  obtain ⟨M₀,hM⟩ := exists_stripCRJetCoefficient_lp C.statePrincipal C.statePotential
    (C.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (C.statePotential_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (B := B) (C := C₀) (fun z _ ↦ (hBound z).1) (fun z _ ↦ (hBound z).2)
  refine ⟨M₀,hM,?_⟩
  apply ContinuousLinearMap.ext
  intro b
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ planes 4 M₀ b, hM, C.stateLinearization_ae b] with z hJet hM hL
  exact hJet.trans ((hM (b.val z)).trans hL.symm)

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
