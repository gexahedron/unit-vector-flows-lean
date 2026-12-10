module

public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactSourceGauge
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity

/-!
# Original compact breaking tubes and equations on one fixed source ball

The selected canonical matrix formula and exact original trace geometry give
uniform physical feature jets, actual weighted source gauges and the full local
native/C1 equation conclusion. The hypotheses are the original endpoint
nondegeneracy and the existing ambient derivative bound of the continuation
component. No feature, gauge, background or equation continuity is assumed.

These theorems use the original admissible frame types and the original
completed section, preglue and weight. Their existential canonical producers
are in `CompactSelection`; existing retained choices are not changed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "M" => D → UnitSphere
local notation "σ" => sphereProductForm D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "Point" => ℝ × ℝ
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance compactContinuityJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {δ : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁} {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The actual negative compact breaking admits original-weight source
trivializations and the full native/C1 equation conclusion at every base neck. -/
theorem negative_compact_hasLocalNativeC1
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ M)
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ M)
    {input : C(ChordInterval, M)} {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)
    (hT : NegativeSplicedFormula T.spliced)
    (hTrace : CompactTraceFamily j₀ j₁ (N := T.start) (negativeBreakingPreglue C w u)
      (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
      (fun R hR ↦ (T.frames R hR).planes))
    (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let W := fun R : Ici T.start ↦ T.frames R R.property
  have hj (R : Ici T.start) := tendstoUniformlyOn_negativeCompactFeatureJet T hT endD hBw R
  have hBackground := continuous_equationJetBackground_of_uniformJets W hj
  obtain ⟨G⟩ := nonempty_sourceGauge_ofCompactTrace j₀ j₁
    (negativeBreakingPreglue C w u)
    (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
    (fun R hR ↦ (T.frames R hR).planes) hTrace
    (fun R ↦ (W R).features)
    (fun R q ↦ by rw [T.features_eq]; rfl)
    (fun R ↦ (W R).features_smooth)
    T.coefficients.featureSet_compact (fun R q ↦ (W R).features_mem q)
    (fun f hf ↦ by
      have h := T.coefficients.featureSet_actual f hf
      simpa only [T.frameFeature_eq, ActualFrameFeature] using h)
    (fun R z hz ↦ (W R).features_deriv_le hz) hj a
  exact ⟨G, negative_hasLocalGaugeNativeC1 T.toNegativeBreakingFrames G hδ hBackground⟩

/-- The actual positive compact breaking admits original-weight source
trivializations and the full native/C1 equation conclusion at every base neck. -/
theorem positive_compact_hasLocalNativeC1
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ M)
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ M)
    {output : C(ChordInterval, M)} {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)
    (hT : PositiveSplicedFormula T.spliced)
    (hTrace : CompactTraceFamily j₀ j₁ (N := T.start) (positiveBreakingPreglue C w u)
      (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
      (fun R hR ↦ (T.frames R hR).planes))
    (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let W := fun R : Ici T.start ↦ T.frames R R.property
  have hj (R : Ici T.start) := tendstoUniformlyOn_positiveCompactFeatureJet T hT endD hBw R
  have hBackground := continuous_equationJetBackground_of_uniformJets W hj
  obtain ⟨G⟩ := nonempty_sourceGauge_ofCompactTrace j₀ j₁
    (positiveBreakingPreglue C w u)
    (fun R hR ↦ (T.spliced.field R (T.spliced_start.trans hR)).ambientFrame)
    (fun R hR ↦ (T.frames R hR).planes) hTrace
    (fun R ↦ (W R).features)
    (fun R q ↦ by rw [T.features_eq]; rfl)
    (fun R ↦ (W R).features_smooth)
    T.coefficients.featureSet_compact (fun R q ↦ (W R).features_mem q)
    (fun f hf ↦ by
      have h := T.coefficients.featureSet_actual f hf
      simpa only [T.frameFeature_eq, ActualFrameFeature] using h)
    (fun R z hz ↦ (W R).features_deriv_le hz) hj a
  exact ⟨G, positive_hasLocalGaugeNativeC1 T.toPositiveBreakingFrames G hδ hBackground⟩

end JainFirst.Unconditional.ContinuationEquationContinuity
