module
public import JainFirst.Unconditional.CompactEndInverse.Columns
public import JainFirst.Unconditional.CompactEndInverse.Outer
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Assemble the three patch estimates and return to the specified length and phase on the original equation. -/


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

local instance compactEndEstimateFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndEstimateDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndEstimateDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndEstimateJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4
variable {W} (P : FixedTest W) (C : OrbitLocation e δ)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (M : MemberLocation X e δ)

def Holds (hδ : 0 ≤ δ) (B L : ℝ) : Prop :=
  ∃ hL : P.neck ≤ L, HasPhysicalJointInverse (P.functional hδ L hL)
    (fderiv ℝ (W.joint L (P.start_le.trans hL)) 0) B

theorem estimate (ξ : Point → Fibre) (hδ : 0 ≤ δ) (hweight : BaseWeight R δ)
    (hv : VectorRecovery (sideOf e) hδ P.reference.test ξ (transportVector P C ξ)
      (stripJetOperator 0 C.planes 4
        (stripDirectionalSymbol C.coefficient (breakingSlope (sideOf e) δ))))
    (f : ℝ → L₀) (hF : Observation M.tube R e.length M.state f)
    (hj : ((stripJetOperator 0 M.planes 4 (stripSmoothWeightSpliceSymbol M.coefficient δ)).coprod
      ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0))).IsInvertible) :
    ∃ B > (0 : ℝ), ∀ᶠ L in atTop, Holds P hδ B L := by
  let c := (stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0)
  obtain ⟨O,hO,hplate⟩ := outer_patch P C ξ hδ hv
  obtain ⟨S,hS⟩ := stationary_patch W hδ hweight
  obtain ⟨A,hA,hback⟩ := M.member_insertion (Y := original W) (memberAt W)
    (sideOf e) hND c hj (aligned_at_ends W).1
  have hc := columns W M f hF
  obtain ⟨B,hB,h⟩ := compact_end_patches ξ (transportVector P C ξ) (sideOf e) hδ
    (fun T ↦ (memberAt W T).planes) (fun T ↦ (memberAt W T).stateSymbol)
    (fun T ↦ (memberAt W T).stateSymbol_ds) (familyColumn W) P.reference.test O S A c
    hO hS hA hplate (by
      filter_upwards [hc] with T ht
      refine ⟨ht.1,fun k ↦ ?_⟩
      filter_upwards [ht.2 k] with z hz
      rw [hback]
      exact hz)
  have he : ∀ᶠ T in atTop, Holds P hδ B (2*T) := by
    filter_upwards [h,long_eq W,eventually_ge_atTop (P.neck/2)] with T ht hn hl
    rw [← hn]
    refine ⟨by linarith,?_⟩
    rw [joint_at_centre]
    have hs : breakingShift (sideOf e) (2*T) = e.phaseShift (long W T) := by
      rw [shift_eq,hn]
    rw [hs] at ht
    exact ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  simpa only [show 2*(L/2) = L by ring] using hN (L/2) (by linarith)

end JainFirst.Unconditional.CompactEndInverse
