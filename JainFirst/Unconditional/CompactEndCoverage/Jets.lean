module
public import JainFirst.Unconditional.CompactEndCoverage.Fields
public import JainFirst.Unconditional.MovingEndCoverage.Jets
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The true two ends control the weighted jet of the entire ambient difference for each compact preglue. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverJetsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverJetsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverJetsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverJetsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


open JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Unconditional.CompactCompositionInverse

theorem difference_jet (m : NondegenerateEnd R.base R.lower R.upper)
    (e : Breaking R) (hw : BaseWeight R δ) :
    ∀ᶠ l in atTop, ∀ {τ : ℝ} (v : Relative R τ e.input e.output),
      MemLp (stripJet δ (fun z : Point ↦
        J (stripMap v.map z) - J (stripMap (e.preglue m l) z))) 4 ν := by
  obtain ⟨hj,hu⟩ := jets hw
  cases e with
  | neg t ht i x y w u =>
    obtain ⟨N,_,hN⟩ := exists_negativeBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).1
    filter_upwards [eventually_ge_atTop N] with l hl τ v
    have hG := hN.at_length l hl
    refine end_ambientDifference_memLp (x := i) (y := y) u.toContinuation w v (hu u) (hj w)
      (hj v) (stripMap v.map) v.smooth 0 (fun _ _ _ ↦ rfl)
      l 0 (l/2+1) (-(l/2)+1) _ hG.smooth ?_ ?_ J (J).contMDiff 4
    · intro z hz h
      exact hG.beyond z hz (by linarith)
    · intro z hz h
      rw [show ((0,0) : Point) = 0 from rfl,sub_zero]
      exact hG.central z hz h
  | pos t ht o x y w u =>
    obtain ⟨N,_,hN⟩ := exists_positiveBreakingPreglueAt_of_tail
      (CompactCompositionError.coordinates m x) w u (|t|+2) (by positivity) (tails R t).2
    filter_upwards [eventually_ge_atTop N] with l hl τ v
    have hG := hN.at_length l hl
    refine end_ambientDifference_memLp (x := y) (y := o) w u.toContinuation v (hj w) (hu u)
      (hj v) (stripMap v.map) v.smooth 0 (fun _ _ _ ↦ rfl)
      0 l (1-l/2) (l/2+1) _ hG.smooth ?_ ?_ J (J).contMDiff 4
    · intro z hz h
      rw [show ((0,0) : Point) = 0 from rfl,add_zero]
      exact hG.central z hz (by linarith)
    · exact hG.beyond

end JainFirst.Unconditional.CompactEndCoverage
