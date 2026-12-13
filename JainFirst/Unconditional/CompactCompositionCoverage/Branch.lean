module

public import JainFirst.Unconditional.CompactCompositionCoverage.Tail
public import JainFirst.Unconditional.CompactCompositionCoverage.Whole
public import JainFirst.Unconditional.CompactCompositionInverse.Packet

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! Every approaching sequence eventually agrees with the chosen correction beyond any fixed length. -/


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

local instance ccBranchFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccBranchDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccBranchDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccBranchJetProper : ProperSpace Jet := by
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

variable {W}

/-- The two prescribed shifts and energy convergence suffice. No hypothesis
on the eventual sequence of homotopy classes enters this predicate. -/
def Tail.Covers (q : Tail W) : Prop :=
  ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) → Tendsto T atTop atTop →
    ∀ v : ∀ n, sol p (T n),
    SmoothReading (I := Iₛ) (fun n ↦ (v n).map) (fun n ↦ -T n) p.left.map →
    SmoothReading (I := Iₛ) (fun n ↦ (v n).map) T p.right.map →
    Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (p.left.energy + p.right.energy)) →
    ∀ A : ℝ, ∀ᶠ n in atTop, ∃ h : q.start ≤ T n,
      A ≤ T n ∧ q.read (T n) h = (v n).map

theorem Tail.covers (q : Tail W) (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (m : NondegenerateEnd R.base R.lower R.upper)
    [Finite R.Outer] [Finite R.Middle]
    {d : ℝ} (hd : 0 < d) (hp : query R d) : q.Covers := by
  intro T hT ht v hleft hright hen A
  have hc := whole hl hu m hd hp T hT ht v hleft hright hen
  filter_upwards [ht.eventually (eventually_ge_atTop q.start),
    ht.eventually (eventually_ge_atTop A), hc.eventually (gt_mem_nhds q.ρ_pos)] with n h hn hv
  exact ⟨h,hn,(q.capture _ h).2.2 (v n) hv⟩

theorem composition_coverage (hδ : 0 < δ)
    (m : NondegenerateEnd R.base R.lower R.upper)
    {d : ℝ} (hd : 0 < d) (hp : query R d)
    (he : Supplied R δ) (hreg : RegularAt R δ R.bf R.br)
    (b : Carrier R δ) (A : Family (actual R δ b) δ) :
    ∃ q : Tail A, q.Covers := by
  obtain ⟨hl,hu,⟨hb,hO⟩,hm,hM⟩ := he
  obtain ⟨q⟩ := rigid_tail b A hδ hl hu hb hm hreg
  exact ⟨q,q.covers hl hu m hd hp⟩

end JainFirst.Unconditional.CompactCompositionCoverage
