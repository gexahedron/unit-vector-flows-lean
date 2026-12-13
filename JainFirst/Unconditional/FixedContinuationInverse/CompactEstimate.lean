module
public import JainFirst.Unconditional.FixedContinuationInverse.Patches
public import JainFirst.Unconditional.FixedContinuationInverse.CompactMember
public import JainFirst.Unconditional.FixedContinuationInverse.CompactOrbit
public import JainFirst.Unconditional.FixedContinuationInverse.Compact

public import JainFirst.Unconditional.CompactCompositionInverse.Weights

/-! The inverse for each actual compact breaking uses the chosen full endpoint and physical reference. -/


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

local notation "Frames" b:max => RetainedCompactBreakingFrames (K.family.data b)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ N P L₀ L₁ L₀ L₁ Cm Cp

def CompactEstimate (hl : low.support = L₀) (hh : high.support = L₁) (K : CompactContinuationFamily (E := E) N P)
    (b : HilbertParameters) (T : RetainedCompactBreakingFrames (K.family.data b)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ low) (fun _ ↦ high) δ N P L₀ L₁ L₀ L₁ Cm Cp)
    {hδ : 0 ≤ δ} (Y : RetainedCompactPhaseContract T hδ) : Prop :=
  ∀ (i : HamiltonianChord P L₀ L₁) (o : HamiltonianChord N L₀ L₁)
    (w : ContinuationStrip (K.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val),
    AtIndex (Z := OneJet) (family := K.family) (a := b) low high δ w 0 →
    (∀ (z : HamiltonianChord N L₀ L₁) (u : Strip N o z) (hu : u.Nonstationary),
      ActualStripStateRegular low high δ u → OrbitOne low high hl hh u →
        ∃ B > (0:ℝ), ∀ᶠ R in atTop,
          InverseAt (T := (T.negative i.val o z w u).toBreakingFrameFamily) (side := false)
            (Y.negative i.val o z w u hu) B R) ∧
    (∀ (z : HamiltonianChord P L₀ L₁) (u : Strip P z i) (hu : u.Nonstationary),
      ActualStripStateRegular low high δ u → OrbitOne low high hl hh u →
        ∃ B > (0:ℝ), ∀ᶠ R in atTop,
          InverseAt (T := (T.positive o.val i z w u).toBreakingFrameFamily) (side := true)
            (Y.positive o.val i z w u hu) B R)

include hLow hHigh hp hn in
theorem compact_estimate [Nonempty (Dart E)]
    (b : HilbertParameters) (hReg : FixedRegular low high L₀ L₁ K δ b)
    (T : Frames b) (hδ : 0 ≤ δ) (refs : RetainedCompactPhysicalReferences T)
    (h : RetainedCompactPhasePredecessor T hδ) :
    CompactEstimate low high hl hh K b T (retainedCompactPhaseContract T hδ refs h) := by
  intro i o w hw
  obtain ⟨Cw,hj⟩ := hReg i o w hw
  obtain ⟨hneg,hpos⟩ := compact_collar low high hl hh K b
  constructor
  · intro z u hu hs hi
    have H := compact_orbit low high hLow hHigh hl hh hn u hu hs hi
    obtain ⟨gap,hGap,hSpec⟩ := hn.1 o
    let F := refs.negative i.val o z w u hu
    have h₀ := h.1 i.val o z w u
    exact F.fixed_inverse hδ h₀.1 h₀.2 hσ low high hLow.2.1 hHigh.2.1 hl hh
      hGap.2 hSpec (rate_zero low high hn hδ)
      (fun t ht ↦ funext (hamiltonianFlow_eq_chordFlow N (Cm o).hamiltonian_flow ht))
      (K.family.exact_negative b) hneg Cw hj H
  · intro z u hu hs hi
    have H := compact_orbit low high hLow hHigh hl hh hp u hu hs hi
    obtain ⟨gap,hGap,hSpec⟩ := hp.1 i
    let F := refs.positive o.val i z w u hu
    have h₀ := h.2 o.val i z w u
    exact F.fixed_inverse hδ h₀.1 h₀.2 hσ low high hLow.2.1 hHigh.2.1 hl hh
      hGap.2 hSpec (rate_zero low high hp hδ)
      (fun t ht ↦ funext (hamiltonianFlow_eq_chordFlow P (Cp i).hamiltonian_flow ht))
      (K.family.exact_positive b) hpos Cw hj H

include hLow hHigh hp hn in
theorem compact_estimate_residual [Nonempty (Dart E)]
    [Finite (HamiltonianChord P L₀ L₁)] [Finite (HamiltonianChord N L₀ L₁)]
    (T : ∀ b, Frames b) (hδ : 0 ≤ δ)
    (refs : ∀ b, RetainedCompactPhysicalReferences (T b))
    (h : ∀ b, RetainedCompactPhasePredecessor (T b) hδ) :
    ∀ᶠ b in residual HilbertParameters,
      CompactEstimate low high hl hh K b (T b)
        (retainedCompactPhaseContract (T b) hδ (refs b) (h b)) := by
  filter_upwards [residual_fixed_regular low high hLow hHigh hl hh K hp hn] with b hb
  exact compact_estimate low high hLow hHigh hl hh K hp hn b hb (T b) hδ (refs b) (h b)

end JainFirst.Unconditional.FixedContinuationInverse
