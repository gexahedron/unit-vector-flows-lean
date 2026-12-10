module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase

/-!
# Dual-norm continuity on the original native neighborhood

Restriction to a smaller parameter neighborhood keeps the actual source
gauge and its fixed source space unchanged. The ambient compact-test
reader and the original source-gauge reader yield operator-norm
continuity on that neighborhood.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict only the continuity domain, while using the very same
weighted source gauge, source norm, weight and phase functional. -/
theorem continuousOn_pulled_sourceFunctional_variableFrame
    {Q : Type} [TopologicalSpace Q] [CompleteSpace E]
    {planes : Q → Bool → ℝ → Submodule ℝ E} {q₀ : Q}
    (G : ContinuousWeightedSourceGaugeFamily planes q₀)
    (K : InteriorPhaseTest E) (δ : ℝ) (hδ : 0 ≤ δ)
    (shift : G.neighborhood → ℝ) (N : Set G.neighborhood)
    (hshift : ContinuousOn shift N)
    (e : G.neighborhood → E ≃L[ℝ] E)
    (he : ContinuousOn (fun q ↦ (e q).toContinuousLinearMap) N) :
    ContinuousOn (fun q : G.neighborhood ↦
      (K.sourceFunctional (planes := planes q.val) hδ (shift q) (e q)).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hphase : Continuous (fun q : N ↦
      K.ambientFunctional δ hδ (shift q.val) (e q.val)) :=
    continuous_ambientFunctional_variableFrame K δ hδ
      (fun q : N ↦ shift q.val)
      (continuousOn_iff_continuous_domRestrict.1 hshift)
      (fun q : N ↦ e q.val)
      (continuousOn_iff_continuous_domRestrict.1 he)
  have h := hphase.clm_comp
    ((G.continuous_sourceEquiv_reader δ hδ 4).comp continuous_subtype_val)
  exact h.congr fun q ↦ (ContinuousLinearMap.comp_assoc _ _ _).symm

namespace OriginalReferencePhase

variable {H M : Type} [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {δ : ℝ} {planes₀ : Bool → ℝ → Submodule ℝ E}
  {u : Strip P input output}
  {S : SpatialStripTube I (M := M) δ planes₀} {a₀ : ℝ}
  (D : OriginalReferencePhase u S a₀)

/-- The fixed physical phase has continuous pulled-back functionals
on any neighborhood where its actual isometric alignment is continuous.
The equation's gauge is used literally at every parameter. -/
theorem continuousOn_pulled_functional
    {Q : Type} [TopologicalSpace Q]
    {planes : Q → Bool → ℝ → Submodule ℝ E} {q₀ : Q}
    (G : ContinuousWeightedSourceGaugeFamily planes q₀)
    (hδ : 0 ≤ δ) (a : G.neighborhood → ℝ) (N : Set G.neighborhood)
    (ha : ContinuousOn a N)
    (e : G.neighborhood → E ≃ₗᵢ[ℝ] E)
    (he : ContinuousOn
      (fun q ↦ (e q).toContinuousLinearEquiv.toContinuousLinearMap) N) :
    ContinuousOn (fun q : G.neighborhood ↦
      (D.functional (planes := planes q.val) hδ (a q) (e q)).comp
        ((G.gauge q).sourceEquiv δ hδ 4).toContinuousLinearMap) N :=
  continuousOn_pulled_sourceFunctional_variableFrame G D.test δ hδ a N ha
    (fun q ↦ (e q).toContinuousLinearEquiv) he

end OriginalReferencePhase

end JainFirst.Unconditional.ContinuationPhysicalPhase

