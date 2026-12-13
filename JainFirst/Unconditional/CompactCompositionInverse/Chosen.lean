module

public import JainFirst.Unconditional.CompactCompositionInverse.Boundary
public import JainFirst.Unconditional.CompactCompositionInverse.AxisJets
public import JainFirst.Unconditional.CompactCompositionInverse.Variation
public import JainFirst.Unconditional.ContinuationBreakingFrames.FlowRotation

import all JainFirst.Native.BlockF2ClosedCore

/-! The native model on the identical round trip, chord and preglue, on the full growing patch. -/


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

local instance compactChosenFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactChosenDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactChosenDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactChosenJetProper : ProperSpace Jet := by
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

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

theorem flow_selected (p : R.Matched) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    p.chart.flow t = chordFlow R.middle 0 t :=
  funext (hamiltonianFlow_eq_chordFlow R.middle p.chart.hamiltonian_flow ht)

def atChord (p : R.Matched) : MiddleChart R.middle p.chord :=
  in_model (g := p.chord) p.chart (flow_selected p 1 ⟨zero_le_one,le_rfl⟩)

def localTube (T : ℝ) : Point × Fibre → Fibre :=
  (atChord p).coordinates hND (restored W T).tube

theorem tube_map (T : ℝ) (z : Point) :
    (restored W T).tube.tube (z,0) = stripMap (p.preglue (neck W T)) z := by
  rw [← MiddleChart.centre_value,(restored W T).centre_map]

theorem localTube_value (T : ℝ) {z : Point} (hz : z ∈ S₀) :
    localTube W T (z,0) =
      (atChord p).read (stripMap (p.preglue (neck W T))) z := by
  rw [localTube,MiddleChart.undone _ _ _ hz,tube_map]
  rfl

theorem centre_small : ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ (Ω T) ∩ S₀,
    chordFlow R.middle z.2 0 ((restored W T).tube.tube (z,0)) ∈ (atChord p).chart.source ∧
      ‖localTube W T (z,0)‖ ≤ ε ∧ (z ∈ Floer.openStrip →
        ‖chartBaseFDeriv (localTube W T) z 0‖ ≤ ε) := by
  intro ε hε
  have hs := middle_small J (rate_of_transverse R.transverse)
    (R.forward.family.exact_positive R.bf) (R.reverse.family.exact_negative R.br)
    (x := p.chord) p.chart p.left p.right hσ (flow_selected p) ε hε
  filter_upwards [hs,eventually_ge_atTop W.start] with T ht hN
  intro z hz
  have h := ht z hz.2 hz.1
  rw [tube_map W T z,localTube_value W T hz.2,neck_eq W hN]
  refine ⟨h.1,h.2.1,?_⟩
  intro ho
  have he : (fun q ↦ localTube W T (q,0)) =ᶠ[𝓝 z]
      (atChord p).read (stripMap (p.preglue T)) := by
    filter_upwards [stripClosed_mem_nhds ho] with q hq
    rw [localTube_value W T hq,neck_eq W hN]
  rw [chartBaseFDeriv,he.fderiv_eq]
  exact h.2.2 ho

end JainFirst.Unconditional.CompactCompositionInverse
