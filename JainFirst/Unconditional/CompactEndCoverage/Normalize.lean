module
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Native
public import JainFirst.Unconditional.CompactEndCoverage.Fields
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

/-! Choose the escaping gluing lengths by the original compact test, before recovering any weighted coordinates. -/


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

local instance compactCoverNormalizeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactCoverNormalizeDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverNormalizeDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverNormalizeJetProper : ProperSpace Jet := by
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


open JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

def escape (e : Breaking R) : Filter ℝ :=
  match e with
  | .neg .. => atBot
  | .pos .. => atTop

variable {W} (P : FixedTest W)

theorem normalize (w : ℕ → C(Square,Target)) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (escape e)) (hReading : CompactReading w a e.orbit.map) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n ↦ r n - |a n|) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, P.reference.phase (shiftedPhysicalMap (e.phaseShift (r n)) (w n)) = 0) ∧
      Tendsto (fun n ↦ shiftedPhysicalMap (e.phaseShift (r n)) (w n)) atTop
        (𝓝 (physicalReadback e.orbit.map)) := by
  let T := P.reference
  have hm := physicalProfile_tendsto_of_compact_windows w e.orbit.map a hReading
  obtain ⟨q,hq,hRoot⟩ := exists_reference_small_returns (W.equation P.neck P.start_le).tube
    T.test.cutoff T.test.smooth T.test.compact T.test.interior T.test.covector T.chart
    T.chart_source T.chart_graph e.orbit (e.phaseShift P.neck)
    (fun z hz ↦ T.centre_tube (T.test_support hz)) T.normalized _ hm
  cases e with
  | neg t ht i x y v u =>
    obtain ⟨r,hr,he,h,hv⟩ := exists_negative_normalized_necks_of_small_returns
      (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm
    exact ⟨r,hr,he,h.mono (fun _ h' ↦ h'.2.2),hv⟩
  | pos t ht o x y v u =>
    obtain ⟨r,hr,he,h,hv⟩ := exists_positive_normalized_necks_of_small_returns
      (fun n ↦ physicalReadback (w n)) (physicalReadback u.map) a q hq hRoot ha hm
    exact ⟨r,hr,he,h.mono (fun _ h' ↦ h'.2.2),hv⟩

end JainFirst.Unconditional.CompactEndCoverage
