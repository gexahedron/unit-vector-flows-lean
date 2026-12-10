module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryGrowingOverlap

/-!
# The same ambient overlap bounds at both strip boundaries

SOURCE CANDIDATE: not compiler accepted.

For fixed neck length and longitudinal coordinate, the literal ambient
difference is continuous in the transverse coordinate. Its interior
value bound therefore extends to both boundary lines with the same
rate, bound and neck threshold. This provides pointwise smallness for
the original finite recovery, without changing its chart or radius.
No boundary derivative or boundary-plane identification is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}

private theorem growing_stripMap_continuous (m : C(Square, M)) :
    Continuous (stripMap m) :=
  m.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

private theorem growing_norm_bound_on_closedStrip
    {e : Point → A} (he : Continuous e) {S : Set ℝ} {B : ℝ}
    (hInterior : ∀ z ∈ openStrip, z.1 ∈ S → ‖e z‖ ≤ B) :
    ∀ z ∈ closedStrip, z.1 ∈ S → ‖e z‖ ≤ B := by
  intro z hz hS
  have ht : z.2 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hz
  have hBound : ∀ t ∈ Ioo (0 : ℝ) 1, ‖e (z.1, t)‖ ≤ B :=
    fun t h ↦ hInterior (z.1, t) h hS
  have hContinuous : Continuous (fun t : ℝ ↦ ‖e (z.1, t)‖) :=
    (he.comp (continuous_const.prodMk continuous_id)).norm
  exact le_on_closure hBound hContinuous.continuousOn continuousOn_const ht

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The same actual negative overlap has the ambient value bound at
both traces, with no change to the original preglue, translation or
weight and with constants fixed before the neck length. -/
theorem exists_negative_ordinaryAmbientDifference_growingClosedValue
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ closedStrip, |z.1 + R / 2| ≤ R / 4 →
        ‖negativeOrdinaryAmbientDifference C w u i R z‖ ≤
          B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨rate, hrate, hgap, B, hB, hBound⟩ :=
    exists_negative_ordinaryAmbientDifference_growingOverlap C w u i hgood hRate hcol
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hBound] with R hBoundR
  have hPre : Continuous (stripMap (negativeBreakingPreglue C w u R)) :=
    growing_stripMap_continuous _
  have hOrd : Continuous (stripMap u.map) := growing_stripMap_continuous _
  have hDifference : Continuous (negativeOrdinaryAmbientDifference C w u i R) :=
    (i.continuous.comp hPre).sub
      ((i.continuous.comp hOrd).comp (continuous_id.add continuous_const))
  apply growing_norm_bound_on_closedStrip hDifference
    (S := {s : ℝ | |s + R / 2| ≤ R / 4})
  intro z hz hWindow
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hBoundR z hz hWindow)

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The original positive overlap satisfies the same value bound on
the closed strip, retaining the literal -R source translation. -/
theorem exists_positive_ordinaryAmbientDifference_growingClosedValue
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ z ∈ closedStrip, |z.1 - R / 2| ≤ R / 4 →
        ‖positiveOrdinaryAmbientDifference C w u i R z‖ ≤
          B * Real.exp (-(rate * (R / 4))) := by
  obtain ⟨rate, hrate, hgap, B, hB, hBound⟩ :=
    exists_positive_ordinaryAmbientDifference_growingOverlap C w u i hgood hRate hcol
  refine ⟨rate, hrate, hgap, B, hB, ?_⟩
  filter_upwards [hBound] with R hBoundR
  have hPre : Continuous (stripMap (positiveBreakingPreglue C w u R)) :=
    growing_stripMap_continuous _
  have hOrd : Continuous (stripMap u.map) := growing_stripMap_continuous _
  have hDifference : Continuous (positiveOrdinaryAmbientDifference C w u i R) :=
    (i.continuous.comp hPre).sub
      ((i.continuous.comp hOrd).comp (continuous_id.sub continuous_const))
  apply growing_norm_bound_on_closedStrip hDifference
    (S := {s : ℝ | |s - R / 2| ≤ R / 4})
  intro z hz hWindow
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hBoundR z hz hWindow)

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
