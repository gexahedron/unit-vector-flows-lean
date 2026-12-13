module
public import JainFirst.Unconditional.CompactPhysicalInverse.Inverse

/-! The actual regular member and its index-one orbit supply a physical inverse at either end. -/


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

local instance fixedEstimateFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance fixedEstimateDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance fixedEstimateDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance fixedEstimateJetProper : ProperSpace Jet := by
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

local instance fixedEstimateOneJetProper : ProperSpace OneJet := by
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

local instance fixedEstimateMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) :=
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

def PhysicalEstimate (hl : low.support = L₀) (hh : high.support = L₁) (K : CompactContinuationFamily (E := E) N P)
    (b : HilbertParameters)
    (Cm : ∀ x : HamiltonianChord N L₀ L₁, ChordFlowCoordinates N L₀ L₁ x.val Wm)
    (Cp : ∀ x : HamiltonianChord P L₀ L₁, ChordFlowCoordinates P L₀ L₁ x.val Wp)
    (hδ : 0 ≤ δ) : Prop :=
  ∀ (i : HamiltonianChord P L₀ L₁) (o : HamiltonianChord N L₀ L₁)
    (w : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val),
    AtIndex (Z := OneJet) (family := K.family) (a := b) low high δ w 0 →
    (∀ (z : HamiltonianChord N L₀ L₁) (u : Strip N o z) (_hu : u.Nonstationary),
      ActualStripStateRegular low high δ u → OrbitOne low high hl hh u →
        ∃ T : NegativeCollar (fun _ ↦ low) (fun _ ↦ high) δ (Cm o) w u,
          (RegularAt T.toBreakingFrameFamily) ∧
          ∃ p : SliceAt u T.toBreakingFrameFamily false hδ,
            AlignedSlice (side := false) (T := T.toBreakingFrameFamily) p ∧
            ∃ B > (0:ℝ), ∀ᶠ R in atTop,
              InverseAt (T := T.toBreakingFrameFamily) (side := false) p B R) ∧
    (∀ (z : HamiltonianChord P L₀ L₁) (u : Strip P z i) (_hu : u.Nonstationary),
      ActualStripStateRegular low high δ u → OrbitOne low high hl hh u →
        ∃ T : PositiveCollar (fun _ ↦ low) (fun _ ↦ high) δ (Cp i) w u,
          (RegularAt T.toBreakingFrameFamily) ∧
          ∃ p : SliceAt u T.toBreakingFrameFamily true hδ,
            AlignedSlice (side := true) (T := T.toBreakingFrameFamily) p ∧
            ∃ B > (0:ℝ), ∀ᶠ R in atTop,
              InverseAt (T := T.toBreakingFrameFamily) (side := true) p B R)

include hLow hHigh hp hn in
theorem physical_estimate [Nonempty (Dart E)]
    (b : HilbertParameters) (hReg : FixedRegular low high L₀ L₁ K δ b)
    (hc : Collars b) (hδ : 0 ≤ δ) :
    PhysicalEstimate low high hl hh K b Cm Cp hδ := by
  intro i o w hw
  obtain ⟨Cw,hj⟩ := hReg i o w hw
  obtain ⟨hneg,hpos⟩ := compact_collar low high hl hh K b
  constructor
  · intro z u hu hs hi
    have H := compact_orbit low high hLow hHigh hl hh hn u hu hs hi
    obtain ⟨gap,hGap,hSpec⟩ := hn.1 o
    obtain ⟨T,hT⟩ := hc.1 i.val o z w u
    obtain ⟨p,hp'⟩ := negative_aligned_phase T hδ hu hT
    refine ⟨T,hT,p,hp',?_⟩
    exact negative_inverse hδ p hp' hσ low high hLow.2.1 hHigh.2.1 hl hh
      hGap.2 hSpec (rate_zero low high hn hδ)
      (fun t ht ↦ funext (hamiltonianFlow_eq_chordFlow N (Cm o).hamiltonian_flow ht))
      (K.family.exact_negative b) hneg Cw hj H
  · intro z u hu hs hi
    have H := compact_orbit low high hLow hHigh hl hh hp u hu hs hi
    obtain ⟨gap,hGap,hSpec⟩ := hp.1 i
    obtain ⟨T,hT⟩ := hc.2 o.val i z w u
    obtain ⟨p,hp'⟩ := positive_aligned_phase T hδ hu hT
    refine ⟨T,hT,p,hp',?_⟩
    exact positive_inverse hδ p hp' hσ low high hLow.2.1 hHigh.2.1 hl hh
      hGap.2 hSpec (rate_zero low high hp hδ)
      (fun t ht ↦ funext (hamiltonianFlow_eq_chordFlow P (Cp i).hamiltonian_flow ht))
      (K.family.exact_positive b) hpos Cw hj H


end JainFirst.Unconditional.CompactPhysicalInverse
