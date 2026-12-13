module
public import JainFirst.Unconditional.CompactPhysicalInverse.Estimate
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCompactPaperEndpoints
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactEscapingLimits

/-! Choose regular compact data before either end is glued. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactPhysicalInverse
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

local instance coupledResidualFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance coupledResidualDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance coupledResidualDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance coupledResidualJetProper : ProperSpace Jet := by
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

local instance coupledResidualOneJetProper : ProperSpace OneJet := by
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

local instance coupledResidualMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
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

variable {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm] [FiniteDimensional ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp] [FiniteDimensional ℝ Wp]
  {Cm : ∀ x : HamiltonianChord N L₀ L₁, ChordFlowCoordinates N L₀ L₁ x.val Wm}
  {Cp : ∀ x : HamiltonianChord P L₀ L₁, ChordFlowCoordinates P L₀ L₁ x.val Wp}

local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Unconditional.ContinuationCoherentCorrections


set_option synthInstance.maxSize 2000

local notation "RegularAt" T:max => ∀ a : Ici (BreakingFrameFamily.start T),
  ∃ G : ContinuousWeightedSourceGaugeFamily
    (fun R : Ici (BreakingFrameFamily.start T) ↦
      (BreakingFrameFamily.frames T R R.property).planes) a,
    ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1
      (fun R : Ici (BreakingFrameFamily.start T) ↦ BreakingFrameFamily.frames T R R.property) G hδ

local notation "Collars" b:max => ContinuousCollars (K.family.data b)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ N P L₀ L₁ L₀ L₁ Cm Cp

open ContinuationChordMatching ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage EquationPassage ContinuationRemovable JainFirst.StripCompactness

local notation "Transverse" P:max => NondegeneratePair (I₀ := low.model) (I₁ := high.model)
  P (hσ).isNondegenerate low.embedding high.embedding (chordFlow P 0)

def physical_end (hl : low.support = L₀) (hh : high.support = L₁) (ht : Transverse N) : NondegenerateEnd N L₀ L₁ :=
  ⟨low,high,inferInstance,inferInstance,inferInstance,inferInstance,hl,hh,ht⟩

include hLow hHigh in
theorem physical_collars (b : HilbertParameters) (hδ : 0 ≤ δ)
    (hm : Transverse N) (hp' : Transverse P) :
    ContinuousCollars (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high)
      δ N P L₀ L₁ L₀ L₁ (CompactCompositionError.coordinates (physical_end low high hl hh hm))
      (CompactCompositionError.coordinates (physical_end low high hl hh hp')) := by
  let m := physical_end low high hl hh hm
  let p := physical_end low high hl hh hp'
  have nm : EndpointRegime hσ N low high := Or.inr ⟨inferInstance,hm⟩
  have np : EndpointRegime hσ P low high := Or.inr ⟨inferInstance,hp'⟩
  refine continuous_physical_collars K b m m p ?_ _ _ hδ
  exact limitLevelsComplete_of_collars hσ (sphereProductInclusion_contMDiff (Dart E))
    (Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E)) _ _ _ nm np
    hLow.2.2.isClosed hHigh.2.2.isClosed hLow.2.2.isClosed hHigh.2.2.isClosed
    (K.family.exact_negative b) (K.family.exact_positive b) hl hh hl hh
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

include hLow hHigh hp hn in
theorem residual_physical_inverse [Nonempty (Dart E)]
    [Finite (HamiltonianChord P L₀ L₁)] [Finite (HamiltonianChord N L₀ L₁)]
    (hm : Transverse N) (hp' : Transverse P) (hδ : 0 ≤ δ) :
    ∀ᶠ b in residual HilbertParameters,
      PhysicalEstimate low high hl hh K b
        (CompactCompositionError.coordinates (physical_end low high hl hh hm))
        (CompactCompositionError.coordinates (physical_end low high hl hh hp')) hδ := by
  filter_upwards [residual_fixed_regular low high hLow hHigh hl hh K hp hn] with b hb
  exact physical_estimate low high hLow hHigh hl hh K hp hn b hb
    (physical_collars low high hLow hHigh hl hh K b hδ hm hp') hδ

end JainFirst.Unconditional.CompactPhysicalInverse
