module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.PaperFinite
public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained

/-!
# Original equation-gauge certificates on the complete paper index

These are literal readers of the predecessor's compact, moving and nine
paper branches. Its own continuous retained selection supplies the gauges;
no new equation-continuity hypothesis is introduced by this application.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationBreakingNonlinear
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- The equation predecessor's actual local gauges, on this exact original
retained family. No continuity of a correction or inverse is assumed. -/
def OriginalFrameData.HasEquationGauges {δ : ℝ} (B : OriginalFrameData δ) (hδ : 0 ≤ δ) : Prop :=
  ∀ a : Ici B.frames.start, ∃ G : ContinuousWeightedSourceGaugeFamily
    (fun R : Ici B.frames.start ↦ (B.frames.frames R.val R.property).planes) a,
    HasLocalGaugeNativeC1
      (fun R : Ici B.frames.start ↦ B.frames.frames R.val R.property) G hδ

section Compact

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)

local instance compactEquationJetProper : ProperSpace (Feature × (Point →L[ℝ] Feature)) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Feature × (Point →L[ℝ] Feature))

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form} {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Read the original compact equation gauges on the same signed frame. -/
theorem compactOriginalFrame_equationGauges
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hContinuous : RetainedCompactIsContinuous T) (hδ : 0 ≤ δ)
    (b : CompactBreakingIndex T) :
    (compactOriginalFrame T b).HasEquationGauges hδ := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · intro a
    obtain ⟨G, hG⟩ := (hContinuous.1 input x y w u).2 a
    exact ⟨G, hG hδ⟩
  · intro a
    obtain ⟨G, hG⟩ := (hContinuous.2 output x y w u).2 a
    exact ⟨G, hG hδ⟩

end Compact

section Moving

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => (Point × (ℝ × Base))
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))

local instance movingEquationBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEquationBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingEquationFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingEquationFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingEquationJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace
local instance movingEquationJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW} {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- Both moving directions keep the same original equation gauges. -/
theorem movingOriginalFrame_equationGauges
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hContinuous : RetainedMovingIsContinuous T) (hδ : 0 ≤ δ)
    (b : MovingBreakingIndex T) :
    (movingOriginalFrame T b).HasEquationGauges hδ := by
  rcases b with ⟨input, x, y, w, u⟩ | ⟨output, x, y, w, u⟩
  · intro a
    obtain ⟨G, hG⟩ := (hContinuous.1 input x y w u).2 a
    exact ⟨G, hG hδ⟩
  · intro a
    obtain ⟨G, hG⟩ := (hContinuous.2 output x y w u).2 a
    exact ⟨G, hG hδ⟩

end Moving

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

local instance equationCarrierTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance equationCarrierTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- All nine branches read the predecessor on their literal original
member and breaking, retaining its already selected source gauge. -/
theorem paperOriginalFrame_equationGauges (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (hContinuous : PaperRetainedIsContinuous hQ W ordinaryAxes F aL δ problem T)
    (b : PaperBreakingIndex hQ W ordinaryAxes F aL δ problem T) :
    (paperOriginalFrame hQ W ordinaryAxes F aL δ problem T b).HasEquationGauges hδ := by
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | compactPhysical i Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | compactFinal i Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | ordinaryToIncoming P s Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | incomingToOrdinary P s Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | selectedCompact pm pp i Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | ordinaryToSelectedIncoming P s p Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | selectedIncomingToOrdinary P s p Kf =>
      exact compactOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2
  | selectedMoving s he p c forward Kf =>
      exact movingOriginalFrame_equationGauges (T b.1) (hContinuous b.1) hδ b.2

/-- The actual continuous retained selection of the equation predecessor
supplies the needed gauges for every chosen original representative. -/
theorem continuousPaperOriginalFrames_equationGauges
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    {ι : Type}
    (selected : ι → AllPaperBreakingIndex hQ W ordinaryAxes F aL δ
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ)) (i : ι) :
    (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ
      (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ) selected i).HasEquationGauges hδ :=
  paperOriginalFrame_equationGauges hQ W ordinaryAxes F aL hδ (selected i).1
    (continuousRetainedPaperFrames hQ W ordinaryAxes F aL hδ (selected i).1)
    (continuousRetainedPaperFrames_continuous hQ W ordinaryAxes F aL hδ (selected i).1)
    (selected i).2

end Paper

end JainFirst.Unconditional.ContinuationCoherentCorrections
