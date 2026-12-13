module
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.CompactEndPhase.Pullback
public import JainFirst.Unconditional.MovingEndInverse.Changes
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Transfer the actual translation vector to the one reference frame at the chosen neck. -/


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

local instance compactEndTransferFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndTransferDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndTransferDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndTransferJetProper : ProperSpace Jet := by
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

theorem vertical_is_matrix (L : ℝ) (hL : W.start ≤ L) (z : Point) :
    (restoredImage W.coefficients).vertical (stripMap (W.equation L hL).features z) =
      stripMap (W.atLength L hL).frame.matrix z := by
  refine Eq.trans (W.readout_centre _ ((W.equation L hL).features_mem
    (stripParameter z.1,chordParameter z.2))).2 ?_
  unfold JainFirst.Unconditional.CompactEndFrames.Family.equation
  rw [(W.atLength L hL).features_eq]
  rfl

abbrev OrbitLocation (e : Breaking R) (δ : ℝ) :=
  StripLocation J Base δ e.orbit.toContinuation
    (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)

variable {W} (P : FixedTest W) (C : OrbitLocation e δ)

def transportVector (ξ : Point → Fibre) (q : Point) : Fibre :=
  C.insert (W.equation P.neck P.start_le) (e.phaseShift P.neck)
    (q + (-(e.phaseShift P.neck),0)) (ξ q)

theorem transport_smooth {ξ : Point → Fibre} (hξ : ContDiffOn ℝ ∞ ξ openStrip) :
    ContDiffOn ℝ ∞ (transportVector P C ξ) openStrip := by
  obtain ⟨_,_,h⟩ := C.uniform_frames W.coefficients
  exact ((h (W.equation P.neck P.start_le) (e.phaseShift P.neck)
    (-(e.phaseShift P.neck))).1.mono fun _ hz ↦ Ioo_subset_Icc_self hz).clm_apply hξ

theorem transfer_once (ξ : Point → Fibre) {L : ℝ} (hL : P.neck ≤ L)
    (z : Point) (hz : z + (e.phaseShift L,0) ∈ componentPhaseWindow P.reference.width) :
    C.insert (W.equation L (P.start_le.trans hL)) (e.phaseShift L) z
        (ξ (z+(e.phaseShift L,0))) = transportVector P C ξ (z+(e.phaseShift L,0)) := by
  let q := z + (e.phaseShift L,0)
  have he : q + (-(e.phaseShift P.neck),0) = q - (e.phaseShift P.neck,0) := by
    ext <;> simp [sub_eq_add_neg]
  have hm := matched_matrix W P.neck L P.start_le (P.start_le.trans hL) P.large
    (P.large.trans hL) q hz
  have hp : q - (e.phaseShift L,0) = z := add_sub_cancel_right _ _
  rw [hp] at hm
  unfold transportVector
  change _ = C.insert _ _ (q + (-(e.phaseShift P.neck),0)) (ξ q)
  rw [he]
  unfold StripLocation.insert FrameImage.change
  dsimp only
  rw [vertical_is_matrix,vertical_is_matrix,hm,sub_add_cancel]

theorem transfer_normalized (ξ : Point → Fibre)
    (hv : ∀ q ∈ openStrip, ξ q = C.tube.frame C.state q
      (mfderiv 𝓘(ℝ,Point) Iₛ (stripMap e.orbit.map) q (1,0))) :
    (∫ q, P.reference.test.cutoff q *
      P.reference.test.covector (transportVector P C ξ q)) = 1 := by
  refine Eq.trans ?_ P.reference.normalized
  apply integral_congr_ae
  filter_upwards with q
  by_cases h : q ∈ tsupport P.reference.test.cutoff
  · have hq := P.reference.test_support h
    let a := e.phaseShift P.neck
    have hc : q - (a,0) ∈ S₀ := by
      change q.2 - (0:ℝ) ∈ Icc (0:ℝ) 1
      rw [sub_zero]
      exact Ioo_subset_Icc_self hq.2
    have hp : stripMap e.orbit.toContinuation.map (q - (a,0)+(a,0)) =
        stripMap (e.preglue m P.neck) (q-(a,0)) := by
      rw [sub_add_cancel]
      exact (P.late _ le_rfl _ hq).symm
    have he : q + (-a,0) = q - (a,0) := by ext <;> simp [sub_eq_add_neg]
    unfold transportVector
    rw [he,(C.frame_pair (W.equation P.neck P.start_le) a hc hp).1,
      ContinuousLinearMap.comp_apply,sub_add_cancel,hv q hq.2]
    exact congrArg (fun x : Fibre ↦ P.reference.test.cutoff q *
      P.reference.test.covector ((W.equation P.neck P.start_le).tube.frame 0 (q-(a,0)) x))
      ((C.tube.frame C.state q).symm_apply_apply
        (mfderiv 𝓘(ℝ,Point) Iₛ (stripMap e.orbit.map) q (1,0)))
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

end JainFirst.Unconditional.CompactEndInverse
