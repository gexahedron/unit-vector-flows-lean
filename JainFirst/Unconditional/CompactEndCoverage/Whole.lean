module
public import JainFirst.Unconditional.CompactEndCoverage.Mass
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

/-! The normalized sequence converges uniformly on the complete compactified square to its own preglue. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage
open JainFirst.Unconditional.CompactCompositionCoverage
  JainFirst.Unconditional.CompactEndResidual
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

local instance compactMassWholeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactMassWholeDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactMassWholeDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactMassWholeJetProper : ProperSpace Jet := by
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


def centreMap : Breaking R → C(Square,Target)
  | .neg _ _ _ _ _ w _ => w.map
  | .pos _ _ _ _ _ w _ => w.map

def centreEnergy : Breaking R → ℝ
  | .neg _ _ _ _ _ w _ => w.energy
  | .pos _ _ _ _ _ w _ => w.energy

theorem whole (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (m : NondegenerateEnd R.base R.lower R.upper)
    [Finite R.Outer] [Finite R.Middle]
    {d : ℝ} (hd : 0 < d) (hp : query R d) (e : Breaking R)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (ht : Tendsto T atTop (𝓝 e.length))
    (v : ∀ n, Relative R (T n) e.input e.output)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (escape e))
    (hc : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) (fun _ ↦ 0) (centreMap e))
    (hauto : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) a e.orbit.map)
    (hen : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (centreEnergy e + e.orbit.toContinuation.energy)))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (he : Tendsto (fun n ↦ r n - |a n|) atTop (𝓝 0))
    (htr : Tendsto (fun n ↦ shiftedPhysicalMap (e.phaseShift (r n)) (v n).map)
      atTop (𝓝 (physicalReadback e.orbit.map))) :
    Tendsto (fun n ↦ dist (v n).map (e.preglue m (r n))) atTop (𝓝 0) := by
  have hf : (paths R).Finite := (finite_range _).union (finite_range _)
  have ho (x : R.Outer) : x.val ∈ paths R := Or.inl ⟨x,rfl⟩
  cases e with
  | neg t h i x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨_,_,hN⟩ := exists_negativeBreakingPreglueAt_of_tail C w u (|t|+2)
      (by positivity) (tails R t).1
    have hn := compact_near_ends hl hu m hd hp T hT ht (i := i) (o := y) v w u a
      (Or.inl ha) hc hauto hen
    exact negative_distance («D» := atData ∘ T) (l := lowSeq) (h := fun _ _ ↦ R.upper)
      C w u hN v hc.values a ha hf (ho y) (ho x) (ho i) hn r hr he htr
  | pos t h o x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨_,_,hN⟩ := exists_positiveBreakingPreglueAt_of_tail C w u (|t|+2)
      (by positivity) (tails R t).2
    have hn := compact_near_ends hl hu m hd hp T hT ht (i := y) (o := o) v w u a
      (Or.inr ha) hc hauto hen
    exact positive_distance («D» := atData ∘ T) (l := lowSeq) (h := fun _ _ ↦ R.upper)
      C w u hN v hc.values a ha hf (ho o) (ho x) (ho y) hn r hr he htr

end JainFirst.Unconditional.CompactEndCoverage
