module

public import JainFirst.Unconditional.CompactCompositionCoverage.Chord
public import JainFirst.Unconditional.CompactRelativeLevels.Read
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Compare

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Exhaustion away from the two comparison windows forces uniform proximity to the finite union of the two complete chord sets. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionCoverage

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

local instance ccAwayFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccAwayDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccAwayDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccAwayJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1


set_option quotPrecheck false in
local notation "sol" q:max t:max => ContinuationStrip (RoundTrip.datum R t)
  (fun _ ↦ R.lower) (fun _ ↦ R.upper) (RoundTrip.Matched.input q).val (RoundTrip.Matched.output q).val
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

def paths (R : RoundTrip E) : Set C(ChordInterval,Target) :=
  range (fun x : R.Outer ↦ x.val) ∪ range (fun x : R.Middle ↦ x.val)

theorem complete {A : StripData (sphereProductForm (Dart E))}
    (L₀ L₁ : Set Target) (hl : IsCompact L₀) (hu : IsCompact L₁)
    (m : NondegenerateEnd A L₀ L₁) :
    LimitLevelsComplete (ContinuationData.ofStripData A) (fun _ ↦ L₀) (fun _ ↦ L₁)
      A A L₀ L₁ L₀ L₁ := by
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (sphereProductInclusion_isometry (Dart E)).isEmbedding
    (B₀ := m.low) (B₁ := m.high) (Or.inr ⟨inferInstance,m.nondegenerate⟩)
    (m.low_support.symm ▸ hl.isClosed) (m.high_support.symm ▸ hu.isClosed)
    m.low_support m.high_support

theorem away (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (m : NondegenerateEnd R.base R.lower R.upper)
    {d : ℝ} (hd : 0 < d) (hp : query R d)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (v : ∀ n, sol p (T n))
    {B : ℝ} (hB : ∀ n, (v n).energy ≤ B)
    (hE : Exhausts (mass («D» := atData ∘ T) (low := lowSeq)
      (x := fun _ ↦ p.input.val) (y := fun _ ↦ p.output.val) v) (two_centres (transition T))) :
    NearBetween («D» := atData ∘ T) (low := lowSeq) v id (transition T) (paths R) := by
  refine near_of_exhausts («D» := atData ∘ T) (low := lowSeq) v (two_centres (transition T))
    two_index hE (selects_transitions T) ?_
  intro σ a i hr hq
  obtain ⟨τ,Z,w,hτ,he,h⟩ := subprofile R.forward R.reverse R.bf R.br R.c
    (x := fun _ ↦ p.input.val) (y := fun _ ↦ p.output.val) hp hT v hB σ a
    (autonomous_region R.forward R.reverse R.bf R.br R.c hr)
  have hc : NondegenerateEnd (if i then R.middle else R.base) R.lower R.upper := by
    cases i
    · exact m
    · exact R.transverse
  obtain ⟨o,ho⟩ := read_chord («D» := atData ∘ T) (low := lowSeq)
    (x := fun _ ↦ p.input.val) (y := fun _ ↦ p.output.val) hND v (hq.keep hτ) hd hB
    (complete R.lower R.upper hl hu hc) he h
  refine ⟨τ,o.val,?_,ho⟩
  cases i
  · exact Or.inl ⟨o,rfl⟩
  · exact Or.inr ⟨o,rfl⟩

end JainFirst.Unconditional.CompactCompositionCoverage
