module
public import JainFirst.Unconditional.CompactEndCoverage.Whole
public import JainFirst.Unconditional.CompactEndCoverage.Capture
public import JainFirst.Unconditional.CompactEndCoverage.Density
public import JainFirst.Unconditional.MovingEndCoverage.Distance
public import JainFirst.Unconditional.MovingEndCoverage.Mass
public import JainFirst.Unconditional.CompactEndCoverage.Normalize

public import JainFirst.Unconditional.CompactCompositionCoverage.Away
public import JainFirst.Unconditional.CompactCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Each end has the prescribed correction tail for all sequences approaching the same ordered pair. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage
open JainFirst.Unconditional.CompactEndResidual
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Unconditional.ContinuationPhaseNormalization
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open CompactCompositionInverse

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

local instance compactMassCoverageFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactMassCoverageDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactMassCoverageDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactMassCoverageJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1


local notation "ν" => (volume.restrict openStrip : Measure Point)

open JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates


open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Unconditional.CompactRelativeLevels
  JainFirst.Unconditional.CompactHomotopyEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.Extraction.SmallEnergy

local notation "query" R₀:max d:max =>
  AllPassages (RoundTrip.forward R₀) (RoundTrip.reverse R₀) (RoundTrip.bf R₀) (RoundTrip.br R₀)
    (RoundTrip.c R₀) (RoundTrip.lower R₀) (RoundTrip.upper R₀) d
local notation "atData" => (fun t ↦ selectedCompactRelativeData R.forward R.reverse R.bf R.br t R.c)
local notation "lowSeq" => (fun (_ : ℕ) (_ : ChordInterval) ↦ R.lower)


variable {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {W : JainFirst.Unconditional.CompactEndFrames.Family m e δ}
  {P : FixedTest W} {hδ : 0 ≤ δ} {M : ℝ} (Q : Tail P hδ M)

/-- The given branch is chosen before the sequence. Use both actual readings
and the sum of their energies. Require equality of both physical outputs. -/
def Tail.Covers : Prop :=
  ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) → Tendsto T atTop (𝓝 e.length) →
    ∀ (v : ∀ n, Relative R (T n) e.input e.output) (a : ℕ → ℝ),
    Tendsto a atTop (escape e) →
    SmoothReading (I := Iₛ) (fun n ↦ (v n).map) (fun _ ↦ 0) (centreMap e) →
    SmoothReading (I := Iₛ) (fun n ↦ (v n).map) a e.orbit.map →
    Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (centreEnergy e + e.orbit.toContinuation.energy)) →
    ∀ A : ℝ, ∀ᶠ n in atTop, ∃ l ≥ A, ∃ h : Q.start ≤ l,
      Q.length l h = T n ∧ Q.read l h = (v n).map

theorem Tail.covers [Finite R.Outer] [Finite R.Middle]
    (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (hw : BaseWeight R δ) {d : ℝ} (hd : 0 < d) (hp : query R d) : Q.Covers := by
  obtain ⟨ε,hε,H⟩ := capture_nearby Q hl hu hw
  intro T hT ht v a ha hc hauto hen A
  obtain ⟨r,hr,he,hphase,htr⟩ := normalize P (fun n ↦ (v n).map) a ha hauto.values
  have hdist := whole hl hu m hd hp e T hT ht v a ha hc hauto hen r hr he htr
  have hs : ∀ᶠ n in atTop, |T n - e.length| < min 1 Q.η := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp ht _ (lt_min zero_lt_one Q.η_pos))
  filter_upwards [hr.eventually (eventually_ge_atTop A),hr.eventually (eventually_ge_atTop Q.start),
    hr.eventually H,hphase,hdist.eventually (gt_mem_nhds hε),hs] with n h hn hH hP hD hT'
  exact ⟨r n,h,hn,hH hn (v n) hT' hD hP⟩

theorem end_coverage (hδ : 0 ≤ δ) (P : FixedTest W)
    {d : ℝ} (hd : 0 < d) (hp : query R d) (he : Supplied R δ)
    {M : ℝ} (hM : 0 < M) (hi : ∀ᶠ l in atTop, ∃ h : P.neck ≤ l,
      HasPhysicalJointInverse (P.functional hδ l h) (fderiv ℝ (W.joint l (P.start_le.trans h)) 0) M) :
    ∃ Q : Tail P hδ M, Q.Covers := by
  obtain ⟨hl,hu,⟨hb,hO⟩,_,hM'⟩ := he
  obtain ⟨Q⟩ := exists_tail P hδ hb hM hi
  exact ⟨Q,Q.covers hl hu hb hd hp⟩

end JainFirst.Unconditional.CompactEndCoverage
