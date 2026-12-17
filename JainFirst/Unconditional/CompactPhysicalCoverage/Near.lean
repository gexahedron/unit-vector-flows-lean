module
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.FixedContinuationInverse.Paper
public import JainFirst.Unconditional.FixedContinuationCoverage.Choose
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCompactPaperEndpoints
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactEscapingLimits
public import JainFirst.Unconditional.ContinuationPreglueCloseness.CompactControl
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Paper
public import JainFirst.Unconditional.CompactPhysicalCoverage.Control

/-! Recover coordinates in the actual coupled collar from the full endpoint jets and traces. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactPhysicalCoverage
open FixedContinuationCoverage ContinuationNearbyCoordinates ContinuationPreglueCloseness
  ContinuationBreakingValueUniqueness ContinuationFiniteEnergy ContinuationSmoothRecovery
  ContinuationBreakingTraces ContinuationChordMatching ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage EquationPassage ContinuationRemovable JainFirst.StripCompactness
open FixedContinuationInverse CompactPhysicalCollar ContinuationEquationContinuity
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance coupledNearFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance coupledNearDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance coupledNearDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance coupledNearJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)



open JainFirst.Native.StripAnalysis JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))


open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {A B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}

local notation "OneFeature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)
local notation "OneJet" => (OneFeature × (Point →L[ℝ] OneFeature))

local instance coupledNearOneJetProper : ProperSpace OneJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ OneFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] OneFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ OneJet

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationActualIndexAttachment
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Native.Slice.Block

local instance coupledNearMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]
  [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
  (hLow : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate) (hHigh : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
  (hl : low.support = L₀) (hh : high.support = L₁)
  {P N : StripData (sphereProductForm (Dart E))}
  (K : CompactContinuationFamily (E := E) N P)
  (hp : Weights P low high L₀ L₁ δ) (hn : Weights N low high L₀ L₁ δ)

attribute [local instance] assemblyJetProper


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "In" => HamiltonianChord P L₀ L₁
local notation "Out" => HamiltonianChord N L₀ L₁
local notation "Sol" b:max i:max o:max => ContinuationStrip (K.family.data b)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (i).val (o).val
local notation "Transverse" P:max => NondegeneratePair (I₀ := low.model) (I₁ := high.model)
  P (hσ).isNondegenerate low.embedding high.embedding (chordFlow P 0)
local notation "SignedSlice" u:max A:max side:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start A) ↦
    (BreakingFrameFamily.frames A R R.property).tube) (breakingShift side) hδ

theorem inclusion_isometry (D₀ : Type) [Fintype D₀] :
    Isometry (cobordismFixedBoundary_sphereProductInclusion D₀) := by
  have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D₀) = sphereProductInclusion D₀ := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  rw [he]
  exact sphereProductInclusion_isometry D₀

include hLow hHigh hl hh hp hn in
theorem negative_nearby (b : HilbertParameters)
    {i : In} {z o : Out}
    {C : ChordFlowCoordinates N L₀ L₁ z.val V}
    {w : Sol b i z} {u : Strip N z o}
    (T : NegativeCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u)
    (hδ : 0 ≤ δ) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  obtain ⟨B⟩ := nonempty_negativeBoundaryTraces low high hLow.2.1.isSmoothEmbedding
    hHigh.2.1.isSmoothEmbedding hl hh T.toNegativeBreakingFrames
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ (inclusion_isometry D) B
  · apply actualReadout_of_fixedCoefficients T.coefficients
    intro f hf
    rw [T.frameFeature_eq f]
    exact T.readout_centre f hf
  · intro R hR v
    exact negativePreglue_ambientDifference_memLp C w u (T.preglue_at.at_length R hR) v
      (member_jets low high K hp hn b w) (member_jets low high K hp hn b v)
      J (J).contMDiff (autonomousEndJets_of_endpointSupplier (jets_from_rates hn.2)
        (u.longitudinalShift R) true J (J).contMDiff) 4

include hLow hHigh hl hh hp hn in
theorem positive_nearby (b : HilbertParameters)
    {o : Out} {z i : In}
    {C : ChordFlowCoordinates P L₀ L₁ z.val V}
    {w : Sol b z o} {u : Strip P i z}
    (T : PositiveCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u)
    (hδ : 0 ≤ δ) :
    NearbyCoordinates T.toBreakingFrameFamily := by
  obtain ⟨B⟩ := nonempty_positiveBoundaryTraces low high hLow.2.1.isSmoothEmbedding
    hHigh.2.1.isSmoothEmbedding hl hh T.toPositiveBreakingFrames
  apply nearbyCoordinates_of_ambientDifference T.toBreakingFrameFamily hδ (inclusion_isometry D) B
  · apply actualReadout_of_fixedCoefficients T.coefficients
    intro f hf
    rw [T.frameFeature_eq f]
    exact T.readout_centre f hf
  · intro R hR v
    exact positivePreglue_ambientDifference_memLp C w u (T.preglue_at.at_length R hR) v
      (member_jets low high K hp hn b w) (member_jets low high K hp hn b v)
      J (J).contMDiff (autonomousEndJets_of_endpointSupplier (jets_from_rates hp.2)
        (u.longitudinalShift (-R)) false J (J).contMDiff) 4


end JainFirst.Unconditional.CompactPhysicalCoverage
