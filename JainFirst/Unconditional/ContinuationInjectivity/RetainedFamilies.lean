module

public import JainFirst.Unconditional.ContinuationInjectivity.RetainedInjectivity
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Original correction and phase data for both breaking signs

The data below are the fields read from one supplied original coherent
correction family and its original physical phase.  There is no existence,
inverse, uniqueness or injectivity field.  The reference is one tube of
the same supplied family; every correction and its physical map is retained
literally.  The data merely expose the original inputs needed by the proof.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "IP" => 𝓘(ℝ, Point)

section Generic

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}

/-- Precisely the needed original correction and fixed-phase fields.
It records one supplied state function and its same original phase
functional.  It neither constructs corrections nor assumes injectivity. -/
structure OriginalSlicedCorrections
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (u : Strip P x y) (shift : ℝ → ℝ) where
  threshold : ℝ
  start_le : T.start ≤ threshold
  rate : ℝ
  constant : ℝ
  rate_pos : 0 < rate
  state : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ (T.frames R (start_le.trans hR)).planes 4
  regional : ∀ R hR, state R hR ∈ (T.frames R (start_le.trans hR)).tube.region
  norm_le : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R))
  referenceNeck : ℝ
  reference_start : T.start ≤ referenceNeck
  test : InteriorPhaseTest X
  chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, X))
    (ModelWithCorners.prod IP I) (Point × X) (Point × M) ∞
  chart_source : chart.source =
    openStrip ×ˢ ball (0 : X) (T.frames referenceNeck reference_start).tube.radius
  chart_graph : (chart : Point × X → Point × M) =
    augmentedTube (T.frames referenceNeck reference_start).tube
  centre : ∀ z ∈ tsupport test.cutoff,
    (T.frames referenceNeck reference_start).tube.tube (z - (shift referenceNeck, 0), 0) =
      stripMap u.map z
  normalized : (∫ z, test.cutoff z * test.covector
    ((T.frames referenceNeck reference_start).tube.frame 0 (z - (shift referenceNeck, 0))
      (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1
  functional : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ (T.frames R (start_le.trans hR)).planes 4 →L[ℝ] ℝ
  pullback : ∀ (R : ℝ) (hR : threshold ≤ R)
    (b : StripW1p δ (T.frames R (start_le.trans hR)).planes 4),
    b ∈ (T.frames R (start_le.trans hR)).tube.region →
    physicalPhase test chart (shift referenceNeck) (ContinuousLinearEquiv.refl ℝ X)
      (shiftedPhysicalMap (shift R) ((T.frames R (start_le.trans hR)).tube.map b)) =
        functional R hR b
  slice : ∀ R hR, functional R hR (state R hR) = 0

namespace OriginalSlicedCorrections

variable {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane
    input output preglue} {u : Strip P x y} {shift : ℝ → ℝ}
  (D : OriginalSlicedCorrections T u shift)

/-- The literal original physical map, with no new recovery or choice. -/
def map (R : ℝ) (hR : D.threshold ≤ R) : C(Square, M) :=
  (T.frames R (D.start_le.trans hR)).tube.map (D.state R hR)

/-- Per-breaking injectivity on a later ray of the same original maps. -/
def NeckInjective : Prop :=
  ∃ B : ℝ, ∃ hB : D.threshold ≤ B,
    ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
      D.map R (hB.trans hR) = D.map R' (hB.trans hR') → R = R'

end OriginalSlicedCorrections

variable {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The original negative statement quantifies every supplied state
family and its original fixed physical phase. -/
def NegativeFamilyNeckInjectivity
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  u.Nonstationary → ∀ D : OriginalSlicedCorrections T.toBreakingFrameFamily u id,
    D.NeckInjective

/-- The positive statement retains the original negative recentering sign. -/
def PositiveFamilyNeckInjectivity
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  u.Nonstationary →
    ∀ D : OriginalSlicedCorrections T.toBreakingFrameFamily u (fun R : ℝ ↦ -R),
      D.NeckInjective

variable [FiniteDimensional ℝ X] [ProperSpace X] [SigmaCompactSpace M]

/-- The final generic negative theorem consumes only the original
correction and physical-phase fields of the supplied data. -/
theorem negativeFamilyNeckInjectivity
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) : NegativeFamilyNeckInjectivity T := by
  intro hu D
  exact negative_retained_neck_injective T hδ hi hu D.threshold D.start_le D.rate_pos
    D.state D.regional D.norm_le D.referenceNeck D.reference_start D.test D.chart
    D.chart_source D.chart_graph D.centre D.normalized D.functional D.pullback D.slice

/-- The same universal implication for a positive breaking. -/
theorem positiveFamilyNeckInjectivity
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) : PositiveFamilyNeckInjectivity T := by
  intro hu D
  exact positive_retained_neck_injective T hδ hi hu D.threshold D.start_le D.rate_pos
    D.state D.regional D.norm_le D.referenceNeck D.reference_start D.test D.chart
    D.chart_source D.chart_graph D.centre D.normalized D.functional D.pullback D.slice

end Generic

attribute [local instance] paperCompactJetProper paperMovingBaseNormedGroup
  paperMovingBaseNormedSpace paperMovingFeatureNormedSpace
  paperMovingFeatureDerivativeNormedSpace paperMovingJetNormedSpace paperMovingJetProper

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs and every matched pair of the supplied compact family. -/
def CompactNeckInjectivity
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyNeckInjectivity (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyNeckInjectivity (T.positive output x y w u).toPositiveBreakingFrames)

/-- The actual compact sphere-product reader is isometric; hence all
generic prerequisites hold for every supplied original compact frame. -/
theorem compactNeckInjectivity
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ
      Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : CompactNeckInjectivity T := by
  have hi : Isometry (cobordismFixedBoundary_sphereProductInclusion D) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using sphereProductInclusion_isometry D
  exact ⟨fun input x y w u ↦ negativeFamilyNeckInjectivity
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi,
    fun output x y w u ↦ positiveFamilyNeckInjectivity
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

/-- The original ambient inclusion is the product of the identity and
the original sphere inclusions. This elementary factor proof is the one
used by `CrossBlock.Confined`, without its independent compactness imports. -/
theorem originalMovingInclusion_isometry :
    Isometry (cobordismFixedBoundary_fullAmbientInclusion D) := by
  have h : ⇑(cobordismFixedBoundary_fullAmbientInclusion D) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion D) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  rw [h]
  exact (isometry_id.prodMap (isometry_subtype_coe.prodMap isometry_subtype_coe)).prodMap
    (sphereProductInclusion_isometry D)

variable
  {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Every supplied moving family, with its own direction, tracks and
full endpoints, has the same two original injectivity implications. -/
def MovingNeckInjectivity
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) : Prop :=
  (∀ input x y w u,
    NegativeFamilyNeckInjectivity (T.negative input x y w u).toNegativeBreakingFrames) ∧
  (∀ output x y w u,
    PositiveFamilyNeckInjectivity (T.positive output x y w u).toPositiveBreakingFrames)

/-- The actual moving ambient reader is isometric. No new confinement
or uniform compactness hypothesis is introduced. -/
theorem movingNeckInjectivity
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane
      δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : MovingNeckInjectivity T := by
  have hi : Isometry (cobordismFixedBoundary_fullAmbientInclusion D) :=
    originalMovingInclusion_isometry
  exact ⟨fun input x y w u ↦ negativeFamilyNeckInjectivity
      (T.negative input x y w u).toNegativeBreakingFrames hδ hi,
    fun output x y w u ↦ positiveFamilyNeckInjectivity
      (T.positive output x y w u).toPositiveBreakingFrames hδ hi⟩

end Moving

end JainFirst.Unconditional.ContinuationInjectivity
