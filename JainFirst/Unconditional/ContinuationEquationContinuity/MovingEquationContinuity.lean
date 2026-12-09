module

public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingSourceGauge
public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationNativeContinuity
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsMoving

/-!
# Attaching the original moving geometry to the full equation

Actual full feature jets determine the faithful canonical background. The
same retained trace planes produce genuine source gauges, and the original
compact residual support proves offset continuity. Consequently the original
completed nonlinear section, its full state derivative, and its compactified
native map share one fixed local source ball. The later geometric attachment
supplies the actual jet convergence from the canonical moving formulas.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {r : ℝ} {hr : 0 < r} {W : NativeCylindricalTestWindow hr} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} {δ : ℝ}
  {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁} {C : ChordFlowCoordinates P L₀ L₁ x.val V}

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The negative moving geometric jet conclusion gives the entire local
native equation conclusion, with no supplied projector, gauge, background,
offset or operator-reader continuity hypothesis. -/
theorem negativeMoving_nativeC1_of_uniformJets
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hTrace : MovingTraceFamily j₀ j₁ (N := T.start)
      (fun R ↦ planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
      (fun R hR ↦ movingAmbientFrame
        (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
      (fun R hR ↦ (T.frames R hR).planes))
    (hJet : ∀ a : Ici T.start, TendstoUniformlyOn
      (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  obtain ⟨G⟩ := nonempty_sourceGauge_ofMovingTrace j₀ j₁ _ _ _ hTrace
    (fun R : Ici T.start ↦ (T.frames R R.property).features)
    (fun R q ↦ by rw [T.features_eq]; rfl)
    (fun R ↦ (T.frames R R.property).features_smooth)
    T.coefficients.featureSet_compact (fun R q ↦ (T.frames R R.property).features_mem q)
    (fun f hf ↦ by
      have h := T.coefficients.featureSet_actual f hf
      rwa [T.frameFeature_eq] at h)
    (fun R z hz ↦ (T.frames R R.property).features_deriv_le hz) hJet a
  have hBg : Continuous (equationJetBackground (fun R : Ici T.start ↦ T.frames R R.property)) :=
    continuous_equationJetBackground_of_uniformJets _ hJet
  exact ⟨G, negative_hasLocalGaugeNativeC1 T.toNegativeBreakingFrames G hδ hBg⟩

/-- The same attachment for the positive original moving family. The
constant at the centre remains the generally nonzero original residual. -/
theorem positiveMoving_nativeC1_of_uniformJets
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hTrace : MovingTraceFamily j₀ j₁ (N := T.start)
      (fun R ↦ planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
      (fun R hR ↦ movingAmbientFrame
        (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
      (fun R hR ↦ (T.frames R hR).planes))
    (hJet : ∀ a : Ici T.start, TendstoUniformlyOn
      (fun R : Ici T.start ↦ featureJet (T.frames R R.property).features)
      (featureJet (T.frames a a.property).features) (𝓝 a) Floer.closedStrip)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  obtain ⟨G⟩ := nonempty_sourceGauge_ofMovingTrace j₀ j₁ _ _ _ hTrace
    (fun R : Ici T.start ↦ (T.frames R R.property).features)
    (fun R q ↦ by rw [T.features_eq]; rfl)
    (fun R ↦ (T.frames R R.property).features_smooth)
    T.coefficients.featureSet_compact (fun R q ↦ (T.frames R R.property).features_mem q)
    (fun f hf ↦ by
      have h := T.coefficients.featureSet_actual f hf
      rwa [T.frameFeature_eq] at h)
    (fun R z hz ↦ (T.frames R R.property).features_deriv_le hz) hJet a
  have hBg : Continuous (equationJetBackground (fun R : Ici T.start ↦ T.frames R R.property)) :=
    continuous_equationJetBackground_of_uniformJets _ hJet
  exact ⟨G, positive_hasLocalGaugeNativeC1 T.toPositiveBreakingFrames G hδ hBg⟩

/-- Actual original endpoint jets and the same fixed continuation derivative
bound imply the entire negative moving native/C1 conclusion. The geometric
full-strip jet convergence is proved internally from the canonical formula. -/
theorem negativeMoving_nativeC1
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hT : NegativeMovingFormula W forward T)
    (hTrace : MovingTraceFamily j₀ j₁ (N := T.start)
      (fun R ↦ planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
      (fun R hR ↦ movingAmbientFrame
        (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
      (fun R hR ↦ (T.frames R hR).planes))
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then y.val else x.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_fullAmbientInclusion D
        (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  negativeMoving_nativeC1_of_uniformJets j₀ j₁ T hTrace
    (tendstoUniformlyOn_negativeMovingFeatureJet T hT hH hEnds hBw) hδ a

/-- The positive moving family has the same original full nonlinear
conclusion, with its own complete endpoint paths and physical shift sign. -/
theorem positiveMoving_nativeC1
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)
    (hT : PositiveMovingFormula W forward T)
    (hTrace : MovingTraceFamily j₀ j₁ (N := T.start)
      (fun R ↦ planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
      (fun R hR ↦ movingAmbientFrame
        (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        ((T.field R hR).ofEq (sphereCoordsC_pullback W forward _).symm))
      (fun R hR ↦ (T.frames R hR).planes))
    (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    (hEnds : ∀ out : Bool, ∃ rate > (0 : ℝ),
      ContinuationEndJetsAt u.toContinuation out (if out then x.val else y.val) rate)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ cobordismFixedBoundary_fullAmbientInclusion D
        (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ :=
  positiveMoving_nativeC1_of_uniformJets j₀ j₁ T hTrace
    (tendstoUniformlyOn_positiveMovingFeatureJet T hT hH hEnds hBw) hδ a

end JainFirst.Unconditional.ContinuationEquationContinuity
