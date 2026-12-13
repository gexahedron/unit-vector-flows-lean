module
public import JainFirst.Unconditional.FixedContinuationInverse.CompactEstimate
public import JainFirst.Unconditional.FixedContinuationInverse.Patches
public import JainFirst.Unconditional.FixedContinuationInverse.CompactMember
public import JainFirst.Unconditional.FixedContinuationInverse.CompactOrbit
public import JainFirst.Unconditional.FixedContinuationInverse.Compact

public import JainFirst.Unconditional.CompactCompositionInverse.Weights

/-! The estimates on both collars hold on a single residual set of the given member parameters. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance fixedBothFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance fixedBothDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance fixedBothDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance fixedBothJetProper : ProperSpace Jet := by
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

local instance fixedBothOneJetProper : ProperSpace OneJet := by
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

local instance fixedBothMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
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

local notation "Frames" b:max => RetainedCompactBreakingFrames (K.family.data b)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ N P L₀ L₁ L₀ L₁ Cm Cp

def EndReady (L₀ L₁ : Set (Dart E → UnitSphere))
    (P : StripData (sphereProductForm (Dart E))) (δ : ℝ) : Prop :=
  low.model.Boundaryless ∧ high.model.Boundaryless ∧
  low.Valid hND ∧ high.Valid hND ∧
  low.support = L₀ ∧ high.support = L₁ ∧
  Finite (HamiltonianChord P L₀ L₁) ∧ Weights P low high L₀ L₁ δ

def CompactFor (K : CompactContinuationFamily (E := E) N P)
    (T : ∀ b, RetainedCompactBreakingFrames (K.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ N P L₀ L₁ L₀ L₁ Cm Cp)
    {hδ : 0 ≤ δ} (Y : ∀ b, RetainedCompactPhaseContract (T b) hδ) : Prop :=
  ∃ (hl : low.support = L₀) (hh : high.support = L₁),
    ∀ᶠ b in residual HilbertParameters,
      CompactEstimate low high hl hh K b (T b) (Y b)

theorem compact_for [Nonempty (Dart E)]
    (hp : EndReady low high L₀ L₁ P δ)
    (hn : EndReady low high L₀ L₁ N δ)
    (T : ∀ b, Frames b) (hδ : 0 ≤ δ)
    (refs : ∀ b, RetainedCompactPhysicalReferences (T b))
    (h : ∀ b, RetainedCompactPhasePredecessor (T b) hδ) :
    CompactFor low high K T (fun b ↦ retainedCompactPhaseContract (T b) hδ (refs b) (h b)) := by
  obtain ⟨hlb,hhb,hL,hH,el,eh,fp,sp⟩ := hp
  let _ : low.model.Boundaryless := hlb
  let _ : high.model.Boundaryless := hhb
  obtain ⟨_,_,_,_,_,_,fn,sn⟩ := hn
  let _ : IsManifold low.model ∞ low.carrier := hL.1
  let _ : IsManifold high.model ∞ high.carrier := hH.1
  exact ⟨el,eh,compact_estimate_residual low high hL hH el eh K sp sn T hδ refs h⟩

end JainFirst.Unconditional.FixedContinuationInverse
