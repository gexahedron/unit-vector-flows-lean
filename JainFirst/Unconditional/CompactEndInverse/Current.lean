module
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.MovingEndInverse.Symbol
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Evaluate the compact state symbol at the represented zero and the selected parameter. -/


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
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndCurrentFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndCurrentDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndCurrentDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndCurrentJetProper : ProperSpace Jet := by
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

theorem current {t : ℝ} (hδ : 0 ≤ δ) (ht : t ∈ Ioo (r.1-1) (r.1+1))
    (x : State) (hx : x ∈ (Tube).core)
    (hBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ (Tube).fullBoundedValue x w) S₀ z‖ ≤ B) :
    ∃ N : Symbol,
      (∀ᵐ z ∂ν, ∀ j : Triple, N z j =
        (Tube).shiftedPairFirstJet (memberPointModel (R.datum t) z) ((Tube).fullBoundedValue x) z j) ∧
      fderiv ℝ (fun y ↦ P.sectionMap (y,(t,R.c))) x = stripJetOperator δ P.reference.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : Fibre, N z (0,v,0) = v) := by
  obtain ⟨_,hs,_,_,_,_,_,hr,_⟩ := P.nativeSection
  have hq : (t,R.c) ∈ compactNeckNeighborhood r.1 := ht
  have hΨ : ContDiffOn ℝ ∞ (fun y ↦ P.sectionMap (y,(t,R.c))) (Tube).region :=
    hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hy ↦ ⟨hy,mem_univ _⟩)
  let C := P.reference
  refine current_symbol (S := Tube) (x := x) (Z := Jet) (β := C.background) (R.datum t)
    C.backgroundDomain C.backgroundDomain_open C.background_mem
    (fun b ↦ P.principal ((t,R.c),b)) (fun b ↦ P.zeroth ((t,R.c),b))
    (contDiffOn_coeff_freeze (t,R.c) P.principal_smooth)
    (contDiffOn_coeff_freeze (t,R.c) P.zeroth_smooth)
    (P.principal_native _ hq) (P.zeroth_native _ hq)
    (fun y ↦ P.sectionMap (y,(t,R.c))) hΨ (fun y hy ↦ (hr y hy _ hq).2) hδ hx hBound

end JainFirst.Unconditional.CompactEndInverse
