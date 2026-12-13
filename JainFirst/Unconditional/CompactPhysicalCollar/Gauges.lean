module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Collar
import all JainFirst.Floer.StripDomain

/-! The very same coupled frames yield local source gauges and continuity of the completed equation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

variable {K : Floer.ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

open StageGluing.Frames.Transport ContinuationEquationContinuity CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

local notation "M" => Target
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

theorem negative_continuous
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ M)
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ M)
    {input : C(ChordInterval, M)} {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    (T : NegativeCollar lowerBrane upperBrane δ C w u)
    (hTrace : CompactTraceFamily j₀ j₁ (N := T.start) (negativeBreakingPreglue C w u)
      T.frame
      (fun R hR ↦ (T.frames R hR).planes))
    (endD : NondegenerateEnd P L₀ L₁)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let W := fun R : Ici T.start ↦ T.frames R R.property
  have hℓ : ContDiffOn ℝ ∞ (stripMap T.clock) S₀ := by
    rw [T.clock_eq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hj (R : Ici T.start) :
      TendstoUniformlyOn (fun L : Ici T.start ↦ featureJet (T.frames L L.property).features)
        (featureJet (T.frames R R.property).features) (𝓝 R) S₀ := by
    simp only [T.features_eq]
    exact negative_control C T.flow w u T.transports endD T.preglue_at T.valid
      (fun r ↦ T.frame r r.property) (fun r ↦ T.follows r r.property) T.clock hℓ R
  have hBackground := continuous_equationJetBackground_of_uniformJets W hj
  obtain ⟨G⟩ := nonempty_sourceGauge_ofCompactTrace j₀ j₁
    (negativeBreakingPreglue C w u)
    T.frame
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

theorem positive_continuous
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ M)
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ M)
    {output : C(ChordInterval, M)} {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    (T : PositiveCollar lowerBrane upperBrane δ C w u)
    (hTrace : CompactTraceFamily j₀ j₁ (N := T.start) (positiveBreakingPreglue C w u)
      T.frame
      (fun R hR ↦ (T.frames R hR).planes))
    (endD : NondegenerateEnd P L₀ L₁)
    (hδ : 0 ≤ δ) (a : Ici T.start) :
    ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
      HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let W := fun R : Ici T.start ↦ T.frames R R.property
  have hℓ : ContDiffOn ℝ ∞ (stripMap T.clock) S₀ := by
    rw [T.clock_eq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hj (R : Ici T.start) :
      TendstoUniformlyOn (fun L : Ici T.start ↦ featureJet (T.frames L L.property).features)
        (featureJet (T.frames R R.property).features) (𝓝 R) S₀ := by
    simp only [T.features_eq]
    exact positive_control C T.flow w u T.transports endD T.preglue_at T.valid
      (fun r ↦ T.frame r r.property) (fun r ↦ T.follows r r.property) T.clock hℓ R
  have hBackground := continuous_equationJetBackground_of_uniformJets W hj
  obtain ⟨G⟩ := nonempty_sourceGauge_ofCompactTrace j₀ j₁
    (positiveBreakingPreglue C w u)
    T.frame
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


end JainFirst.Unconditional.CompactPhysicalCollar
