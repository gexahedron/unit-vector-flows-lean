module
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The straightened center and its derivative are small throughout the translated neck. -/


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

local instance compactEndSmallFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndSmallDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndSmallDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndSmallJetProper : ProperSpace Jet := by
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

def middleMap (m : NondegenerateEnd R.base R.lower R.upper) (e : Breaking R) (T : ℝ) :=
  stripMap (splice (e.chart m) e.left e.right T)

theorem mid_estimate (m : NondegenerateEnd R.base R.lower R.upper) (e : Breaking R)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ z ∈ S₀, |z.1| < 7*T/16 →
      chordFlow R.base z.2 0 (middleMap m e T z) ∈ (chartAt m e).chart.source ∧
        ‖(chartAt m e).read (middleMap m e T) z‖ ≤ ε ∧
        (z ∈ openStrip → ‖fderiv ℝ ((chartAt m e).read (middleMap m e T)) z‖ ≤ ε) := by
  have h := flow_end m e
  cases e with
  | neg t ht i x y w u =>
    exact end_middle_small J (rate_of_transverse m)
      (l := 0) (autonomous_exact R.base _) (tails R t).1.coefficients
      (x := x) (coordinates m x) u.toContinuation w hσ h ε hε
  | pos t ht o x y w u =>
    exact end_middle_small J (rate_of_transverse m)
      (r' := 0) (tails R t).2.coefficients (autonomous_exact R.base _)
      (x := x) (coordinates m x) w u.toContinuation hσ h ε hε

theorem late_shift (m : NondegenerateEnd R.base R.lower R.upper) (e : Breaking R) :
    ∀ᶠ T in atTop, ∀ z : Point,
      stripMap (e.preglue m (2*T)) z =
      middleMap m e T (z + (-breakingCenter (sideOf e) T,0)) := by
  have ht : Tendsto (fun t : ℝ ↦ 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (e.preglue_geometry m)] with T h
  rintro ⟨s,t⟩
  rw [h.1,shift_center,stripMap_compactStripShift,Prod.mk_add_mk,add_zero,
    show 2*T/2 = T by ring]
  rfl

theorem small_on_neck :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ (Ω T) ∩ S₀,
      chordFlow R.base z.2 0 ((memberAt W T).tube.tube (z,0)) ∈ (chartAt m e).chart.source ∧
      ‖coordinatesAt W T (z,0)‖ ≤ ε ∧ (z ∈ Floer.openStrip →
        ‖chartBaseFDeriv (coordinatesAt W T) z 0‖ ≤ ε) := by
  intro ε hε
  filter_upwards [mid_estimate m e ε hε,long_eq W,late_shift m e] with T ht hL hshift
  let c : Point := (-breakingCenter (sideOf e) T,0)
  have hc (z : Point) : (z+c).2 = z.2 := add_zero _
  intro z hz
  have hw : |(z+c).1| < 7*T/16 := by
    change |z.1 + -breakingCenter (sideOf e) T| < 7*T/16
    rw [← sub_eq_add_neg]
    exact hz.1
  have hs : z+c ∈ S₀ := by
    change (z+c).2 ∈ Icc (0:ℝ) 1
    rw [hc]
    exact hz.2
  have h := ht (z+c) hs hw
  let g := (chartAt m e).read (middleMap m e T)
  have he (q : Point) (hq : q ∈ S₀) : coordinatesAt W T (q,0) = g (q+c) := by
    rw [in_coordinates W _ hq,hL]
    unfold g MiddleChart.read
    rw [hc,hshift]
  rw [at_centre,hL,hshift,he z hz.2]
  refine ⟨?_,h.2.1,?_⟩
  · rw [← hc z]
    exact h.1
  intro ho
  have hf : (fun q ↦ coordinatesAt W T (q,0)) =ᶠ[𝓝 z] fun q ↦ g (q+c) :=
    by filter_upwards [stripClosed_mem_nhds ho] with q hq; exact he q hq
  rw [chartBaseFDeriv,hf.fderiv_eq,fderiv_comp_add_right]
  apply h.2.2
  rw [hc]
  exact ho

end JainFirst.Unconditional.CompactEndInverse
