module

public import JainFirst.Unconditional.ContinuationNativeContinuity.Interfaces
public import JainFirst.Unconditional.ContinuationBreakingFrames.Paper

/-!
# Native continuity on the retained continuation rays

The statements quantify over the original threshold, state function and
source gauges. Both breaking signs use their original frame family and
original compactified physical map. The two retained-family predicates cover
all supplied compact and moving breakings without choosing a new family.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- Inclusion of the correction family's original ray into the retained
frame ray. The real neck parameter is unchanged. -/
def neckInclusion {start N : ℝ} (hN : start ≤ N) : Ici N → Ici start :=
  fun R ↦ ⟨R.val, hN.trans R.property⟩

theorem continuous_neckInclusion {start N : ℝ} (hN : start ≤ N) :
    Continuous (neckInclusion hN) :=
  continuous_subtype_val.subtype_mk _

section Ray

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ start : ℝ} {planes : Ici start → Bool → ℝ → Submodule ℝ E}
  (T : ∀ R : Ici start, SpatialStripTube I (M := M) δ (planes R)) (hδ : 0 ≤ δ)

/-- Source-continuous regional states have their literal native maps
continuous on their entire original closed ray, including its initial neck. -/
def TubeRayContinuity : Prop :=
  ∀ (N : ℝ) (hN : start ≤ N)
    (gauges : ∀ R : Ici N, ContinuousWeightedSourceGaugeFamily planes (neckInclusion hN R))
    (state : ∀ R : Ici N, StripW1p δ (planes (neckInclusion hN R)) 4),
    (∀ R, state R ∈ (T (neckInclusion hN R)).region) →
    SourceCoordinatesContinuous (neckInclusion hN) hδ state gauges →
    Continuous (fun R ↦ (T (neckInclusion hN R)).map (state R))

/-- The full regional geometric readout applies to every supplied coherent
state family and its own gauges, without increasing its threshold. -/
theorem tubeRayContinuity_of_regional
    (hReadout : ∀ (a : Ici start) (G : ContinuousWeightedSourceGaugeFamily planes a),
      RegionalReadoutContinuous T G hδ) : TubeRayContinuity T hδ := by
  intro N hN gauges state hRegional hCoordinates
  exact continuous_nativeMap_of_sourceCoordinates T (neckInclusion hN)
    (continuous_neckInclusion hN) gauges hδ state hRegional hCoordinates
    (fun R ↦ hReadout (neckInclusion hN R) (gauges R))

end Ray

section Breakings

variable {E H M Amb F V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- The same negative breaking recovery maps on every original coherent ray. -/
abbrev NegativeRecoveryContinuity
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) : Prop :=
  TubeRayContinuity (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ

/-- The same positive breaking recovery maps, with their original sign and
outer endpoints and without changing the state function or phase. -/
abbrev PositiveRecoveryContinuity
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) (hδ : 0 ≤ δ) : Prop :=
  TubeRayContinuity (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ

end Breakings

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

variable {D : Type} [Fintype D]

section Compact

local notation "CompactFibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "CompactAmb" => D → Vec3
local notation "CompactFeature" => ℝ × CobordismFixedBoundaryFeatures CompactFibre CompactAmb

local instance compactContinuityJetProper :
    ProperSpace (CompactFeature × (Point →L[ℝ] CompactFeature)) := by
  let _ : FiniteDimensional ℝ (CompactFibre →L[ℝ] CompactAmb) :=
    ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ CompactFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CompactFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (CompactFeature × (Point →L[ℝ] CompactFeature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs of every matched pair in the same supplied compact family. -/
def CompactRecoveryContinuity
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop :=
  (∀ input x y w u,
    NegativeRecoveryContinuity (T.negative input x y w u).toNegativeBreakingFrames hδ) ∧
  (∀ output x y w u,
    PositiveRecoveryContinuity (T.positive output x y w u).toPositiveBreakingFrames hδ)

end Compact

section Moving

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "MovingFibre" => (ℂ × (R² × R²)) × (D → R²)
local notation "MovingAmb" => (ℂ × (Vec3 × Vec3)) × (D → Vec3)
local notation "MovingBase" => CobordismFixedBoundaryFeatures MovingFibre MovingAmb
local notation "MovingFeature" => Point × (ℝ × MovingBase)
local notation "MovingJet" => MovingFeature × (Point →L[ℝ] MovingFeature)

local instance movingContinuityBaseNormedGroup : NormedAddCommGroup MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingContinuityBaseNormedSpace : NormedSpace ℝ MovingBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingContinuityFeatureNormedSpace : NormedSpace ℝ MovingFeature := Prod.normedSpace
local instance movingContinuityFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] MovingFeature) := by
  let _ : SMulCommClass ℝ ℝ MovingFeature := smulCommClass_self ℝ MovingFeature
  exact ContinuousLinearMap.toNormedSpace
local instance movingContinuityJetNormedSpace : NormedSpace ℝ MovingJet := Prod.normedSpace
local instance movingContinuityJetProper : ProperSpace MovingJet := by
  let _ : FiniteDimensional ℝ (MovingFibre →L[ℝ] MovingAmb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ MovingFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] MovingFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ MovingJet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both signs of every matched pair in the same supplied moving family;
the original moving direction is retained as a parameter. -/
def MovingRecoveryContinuity
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp) (hδ : 0 ≤ δ) : Prop :=
  (∀ input x y w u,
    NegativeRecoveryContinuity (T.negative input x y w u).toNegativeBreakingFrames hδ) ∧
  (∀ output x y w u,
    PositiveRecoveryContinuity (T.positive output x y w u).toPositiveBreakingFrames hδ)

end Moving

end JainFirst.Unconditional.ContinuationNativeContinuity
