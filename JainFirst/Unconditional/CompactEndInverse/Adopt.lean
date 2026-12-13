module
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.MovingEndInverse.Physical
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Recover the actual state and its first jet inside a possibly displaced compact chart. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndAdoptFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactEndAdoptDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndAdoptDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndAdoptJetProper : ProperSpace Jet := by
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

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


open JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4

open JainFirst.Unconditional.CompactEndFrames

variable {i o : R.Outer} {r : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding R.transverse.low.model (sphereProductModel (Dart E)) ∞
    R.transverse.low.carrier (Dart E → UnitSphere)}
  {j₁ : SmoothEmbedding R.transverse.high.model (sphereProductModel (Dart E)) ∞
    R.transverse.high.carrier (Dart E → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData R.forward R.reverse R.bf R.br r.1 r.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val}
  (P : RetainedCompactSectionConstruction R.forward R.reverse R.bf R.br r j₀ j₁ u δ)

local notation "Tube" => P.reference.tube
local notation "State" => StripW1p δ P.reference.planes 4
local notation "Img" => FrameImage Fibre Amb (Feature × Fibre)

theorem adopt (G : FixedSphereProductReadoutGeometry P.reference) (hδ : 0 ≤ δ)
    (x : State) (hx : x ∈ (Tube).region) {t : ℝ} (v : Relative R t i o)
    (he : (Tube).map x = v.map) (hEnd : ContinuationStripFullEndJets v δ) :
    x ∈ (Tube).core ∧
    (∃ B ≥ (0 : ℝ), ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ (Tube).fullBoundedValue x w) S₀ z‖ ≤ B) ∧
    ∃ g : Img, g.Represents J (Tube) x
      (fun z ↦ (P.reference.feature z,(Tube).fullBoundedValue x z)) := by
  let C := P.reference
  have hc : x ∈ (Tube).core := by
    refine core_of_native_of_readout hδ (Tube) J G.compactFeature ?_ C.readout C.readout_smooth ?_
      (R.datum t) (fun _ ↦ R.lower) (fun _ ↦ R.upper) i.val o.val x hx v he
    · rw [← G.feature_eq_stripMap]
      exact C.feature_smooth
    · rw [← G.feature_eq_stripMap]
      exact C.readout_eq
  have hB := global_firstJet_bound_of_continuationStripFullEndJets hEnd J (J).contMDiff
  rw [← he] at hB
  refine ⟨hc, displaced_image (S := Tube) (x := x) (incl := J) (X := Feature) hc C.feature C.feature_smooth C.background
    C.background_jet C.readout C.readout_smooth C.readout_eq ?_ hB⟩
  · intro j hj b hb
    have hmem : (j,b) ∈ C.backgroundDomain ×ˢ ball (0 : Fibre) C.tube.radius :=
      ⟨C.background_mem hj,hb⟩
    have hh := C.coefficientDomain hmem
    exact hh.1

end JainFirst.Unconditional.CompactEndInverse
