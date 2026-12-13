module
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.MovingEndInverse.Align
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Identify the actual central member and the shifted autonomous part on the two exterior patches. -/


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

local instance compactEndAlignmentFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndAlignmentDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndAlignmentDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndAlignmentJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.HomotopyEndBreakingPreglue
open JainFirst.Native.Slice.Block

def centralInput : Breaking R → R.Outer
  | .neg _ _ i _ _ _ _ => i
  | .pos _ _ _ x _ _ _ => x

def centralOutput : Breaking R → R.Outer
  | .neg _ _ _ x _ _ _ => x
  | .pos _ _ o _ _ _ _ => o

def central : (e : Breaking R) → Relative R e.length (centralInput e) (centralOutput e)
  | .neg _ _ _ _ _ w _ => w
  | .pos _ _ _ _ _ w _ => w

def original (T : ℝ) := e.preglue m (long W T)

theorem aligned_at_ends :
    aligned (sideOf e) (central e).map e.orbit.map (original W) := by
  have ht : Tendsto (fun T : ℝ ↦ 2*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  cases e with
  | neg t ht' i x y w u =>
    obtain ⟨L,_,h⟩ := exists_negativeBreakingPreglueAt_of_tail
      (coordinates m x) w u (|t|+2) (by positivity) (tails R t).1
    constructor
    · filter_upwards [ht.eventually (eventually_ge_atTop L),long_eq W,
        eventually_ge_atTop (16:ℝ)] with T hT hn h₀ z hz
      have hh : T/16 < z.1 := hz.1
      unfold original
      rw [hn]
      refine ((h.at_length _ hT).central _ ?_ ?_).symm
      · change z.2 + 0 ∈ Icc (0:ℝ) 1
        rw [add_zero]
        exact hz.2
      · change -(2*T/2)+1 ≤ z.1 + -T
        linarith
    · filter_upwards [ht.eventually (eventually_ge_atTop L),long_eq W,
        eventually_ge_atTop (16:ℝ)] with T hT hn h₀ z hz
      have hh : z.1 < -T/16 := hz.1
      intro q
      unfold original
      rw [hn]
      refine ((h.at_length _ hT).beyond q ?_ ?_).symm
      · change z.2 + 0 ∈ Icc (0:ℝ) 1
        rw [add_zero]
        exact hz.2
      · change z.1 + -T ≤ -(2*T/2)-1
        linarith
  | pos t ht' o x y w u =>
    obtain ⟨L,_,h⟩ := exists_positiveBreakingPreglueAt_of_tail
      (coordinates m x) w u (|t|+2) (by positivity) (tails R t).2
    have hc (T : ℝ) : breakingCenter true T = T := neg_neg T
    constructor
    · filter_upwards [ht.eventually (eventually_ge_atTop L),long_eq W,
        eventually_ge_atTop (16:ℝ)] with T hT hn h₀ z hz
      have hh : z.1 < -T/16 := hz.1
      unfold original
      rw [hn,sideOf,hc]
      refine ((h.at_length _ hT).central _ ?_ ?_).symm
      · change z.2 + 0 ∈ Icc (0:ℝ) 1
        rw [add_zero]
        exact hz.2
      · change z.1 + T ≤ 2*T/2-1
        linarith
    · filter_upwards [ht.eventually (eventually_ge_atTop L),long_eq W,
        eventually_ge_atTop (16:ℝ)] with T hT hn h₀ z hz
      have hh : T/16 < z.1 := hz.1
      intro q
      have he : q + (-(2*T),0) = q - (2*T,0) := by ext <;> simp [sub_eq_add_neg]
      unfold original
      rw [hn,sideOf,show breakingShift true (2*T) = -(2*T) from rfl,he]
      refine ((h.at_length _ hT).beyond q ?_ ?_).symm
      · change z.2 + 0 ∈ Icc (0:ℝ) 1
        rw [add_zero]
        exact hz.2
      · change 2*T/2+1 ≤ z.1 + - -T
        linarith

end JainFirst.Unconditional.CompactEndInverse
