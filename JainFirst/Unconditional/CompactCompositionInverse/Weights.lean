module

public import JainFirst.Unconditional.CompactCompositionInverse.Pair
public import JainFirst.Floer.V4.PairExistence.ChordEndRealization

/-! Choose the single weight before selecting the rigid factors, uniformly over complete chords at each of the two ends. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactWeightFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactWeightDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactWeightDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactWeightJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1

open JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {A B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}

def Weights (P : StripData (sphereProductForm (Dart E)))
    (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (L₀ L₁ : Set (Dart E → UnitSphere)) (δ : ℝ) : Prop :=
  (∀ g : HamiltonianChord P L₀ L₁, ∃ gap, AdmissibleWeight δ gap ∧
    EndSpectralRealization P low high (chordFlow P 0) g gap) ∧
  EndpointRateSupplier P L₀ L₁ δ

/-- This threshold concerns only the ends. Neither the continuation family nor
its member nor its solutions have yet been chosen. -/
theorem weights_eventually (m : NondegenerateEnd A L₀ L₁)
    [Finite (HamiltonianChord A L₀ L₁)] :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Weights A m.low m.high L₀ L₁ δ := by
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  have hs : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g : HamiltonianChord A L₀ L₁, ∃ gap,
      AdmissibleWeight δ gap ∧ EndSpectralRealization A m.low m.high (chordFlow A 0) g gap := by
    refine eventually_all.mpr fun g ↦ ?_
    obtain ⟨gap,hg⟩ := exists_endSpectralRealization_chordFlow A hND m.low m.high
      m.low_support m.high_support m.nondegenerate g
    have hp : 0 < gap := by
      obtain ⟨_,_,_,_,_,_,_,_,_,hr⟩ := hg
      exact hr.1
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with δ hδ h
    exact ⟨gap,⟨hδ,h⟩,hg⟩
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (out : Bool) (g : HamiltonianChord A L₀ L₁),
      ∀ {K : ContinuationData (sphereProductForm (Dart E))} {s₀ : ℝ},
        K.ExactOnStripData A (cobordismFixedBoundary_endRay out s₀) →
        ∀ {l h : ChordInterval → Set Target} {i o : C(ChordInterval, Target)},
          (∀ s ∈ cobordismFixedBoundary_endRay out s₀, l (stripParameter s) = L₀) →
          (∀ s ∈ cobordismFixedBoundary_endRay out s₀, h (stripParameter s) = L₁) →
          ∀ u : ContinuationStrip K l h i o, (if out then o else i) = g.val →
          ∃ r : ℝ, 0 < r ∧ δ < r ∧ ContinuationEndJetsAt u out g.val r := by
    refine eventually_all.mpr fun out ↦ eventually_all.mpr fun g ↦ ?_
    obtain ⟨p,q,hp,hq,⟨Y⟩⟩ := exists_finalFrameWitness hσ A m.low m.high m.low_support
      m.high_support m.nondegenerate g out
    filter_upwards [(eventually_lt_nhds Y.rate_pos).filter_mono nhdsWithin_le_nhds]
      with δ hd K s hExact l h i o hl hh u hu
    exact ⟨Y.rate,Y.rate_pos,hd,(exists_compactContinuation_endJets_of_witness hσ
      m.low_support m.high_support m.nondegenerate.1 m.nondegenerate.2.1 out
      hExact hl hh u g hu hp hq Y).2⟩
  filter_upwards [hs,ht] with δ hδ hj
  refine ⟨hδ,?_⟩
  intro K out s hExact l h i o hl hh u g hu
  exact hj out g hExact hl hh u hu


end JainFirst.Unconditional.CompactCompositionInverse
