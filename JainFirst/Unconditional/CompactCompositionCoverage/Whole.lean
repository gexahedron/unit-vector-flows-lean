module

public import JainFirst.Unconditional.CompactCompositionCoverage.Away
public import JainFirst.Unconditional.CompactCompositionCoverage.Compare
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed

public import JainFirst.Unconditional.CompactCompositionInverse.Finite
public import JainFirst.Unconditional.CompactCompositionFrames.Bounds

/-! A sequence approaching a compact composition is uniformly close to its physical splice at its own lengths. -/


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

local instance ccWholeFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance ccWholeDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance ccWholeDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance ccWholeJetProper : ProperSpace Jet := by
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

theorem whole (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (m : NondegenerateEnd R.base R.lower R.upper)
    [Finite R.Outer] [Finite R.Middle]
    {d : ℝ} (hd : 0 < d) (hp : query R d)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (ht : Tendsto T atTop atTop)
    (v : ∀ n, sol p (T n))
    (hleft : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) (fun n ↦ -T n) p.left.map)
    (hright : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) T p.right.map)
    (hen : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (p.left.energy + p.right.energy))) :
    Tendsto (fun n ↦ dist (v n).map (p.preglue (T n))) atTop (𝓝 0) := by
  let e : Bool → Point → ℝ
    | false => continuationDensity (R.forward.family.data R.bf) p.left.map
    | true => continuationDensity (R.reverse.family.data R.br) p.right.map
  have hi : ∀ k, IntegrableOn (e k) S₀ := by
    rintro (_|_)
    · exact continuationDensity_integrable_closed p.left
    · exact continuationDensity_integrable_closed p.right
  have hj : ∀ k, ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity (R.datum (T n)) (v n).map
        (q+(transition T k n,0))) atTop (𝓝 (e k q)) := by
    intro k q hq
    cases k
    · refine density_of_reading («D» := atData ∘ T) (low := lowSeq)
        (x := fun _ ↦ p.input.val) (y := fun _ ↦ p.output.val) v p.left hleft hq ?_
      filter_upwards [ht.eventually (eventually_ge_atTop 1),
          ht.eventually (eventually_ge_atTop q.1)] with n hn hn'
      have h : q.1 + -T n ≤ 0 := by linarith
      have hh := (off_core R.forward R.reverse R.bf R.br R.c (t := T n)
        (q.1 + -T n,q.2) (Or.inl h)).trans
        (selectedCompactRoundTrip_forward R.forward R.reverse R.bf R.br hn
          (h.trans (hT n)) q.2)
      have hq' : q+(-T n,0) = (q.1 + -T n,q.2) := by ext <;> simp
      rw [hq']
      intro x
      have he : ∀ z : Point, z = q →
          (R.forward.family.data R.bf).complexStructure.tangentEndomorphism (z,x) =
          (R.forward.family.data R.bf).complexStructure.tangentEndomorphism (q,x) := by
        rintro _ rfl
        rfl
      exact (hh.2 x).trans (he (q.1 + -T n + T n,q.2) (by ext <;> simp))
    · refine density_of_reading («D» := atData ∘ T) (low := lowSeq)
        (x := fun _ ↦ p.input.val) (y := fun _ ↦ p.output.val) v p.right hright hq ?_
      filter_upwards [ht.eventually (eventually_ge_atTop 1),
          ht.eventually (eventually_ge_atTop (1-q.1))] with n hn hn'
      have h : 1 ≤ q.1 + T n := by linarith
      have hh := (off_core R.forward R.reverse R.bf R.br R.c (t := T n)
        (q.1 + T n,q.2) (Or.inr h)).trans
        (selectedCompactRoundTrip_reverse R.forward R.reverse R.bf R.br hn
          (le_trans (sub_le_self 1 (hT n)) h) q.2)
      have hq' : q+(T n,0) = (q.1+T n,q.2) := by ext <;> simp
      rw [hq']
      intro x
      have he : ∀ z : Point, z = q →
          (R.reverse.family.data R.br).complexStructure.tangentEndomorphism (z,x) =
          (R.reverse.family.data R.br).complexStructure.tangentEndomorphism (q,x) := by
        rintro _ rfl
        rfl
      exact (hh.2 x).trans (he (q.1 + T n - T n,q.2) (by ext <;> simp))
  have hE := two_exhaust («D» := atData ∘ T) (lower := lowSeq)
    (x := p.input.val) (y := p.output.val) v (transition T) (transitions_separated ht)
    hi hj (by
      rw [show (∫ q in S₀, e false q) = p.left.energy from continuation_integral_closed_eq_energy p.left,
          show (∫ q in S₀, e true q) = p.right.energy from continuation_integral_closed_eq_energy p.right]
      exact hen)
  obtain ⟨B,hB⟩ := hen.bddAbove_range
  have hn := away (p := p) hl hu m hd hp T hT v (B := B) (fun n ↦ hB (mem_range_self n)) hE
  have hf : (paths R).Finite := (finite_range _).union (finite_range _)
  refine flowed_distance («D» := atData ∘ T) (l := lowSeq) (h := fun _ _ ↦ R.upper)
    v p.chord p.chart p.left p.right p.preglue ?_ T ht hleft.values hright.values
    hf (Or.inl ⟨p.output,rfl⟩) (Or.inr ⟨p.chord,rfl⟩) (Or.inl ⟨p.input,rfl⟩) ?_
  · filter_upwards [p.admissible] with t hg
    exact ⟨fun _ h ↦ hg.read _ h,p.outer_chords hg⟩
  intro ε hε
  obtain ⟨r,hr⟩ := hn ε hε
  refine ⟨r,?_⟩
  filter_upwards [hr] with n hn' s hs₀ hs₁
  exact hn' s (by rintro (_|_); exact hs₀; exact hs₁)

end JainFirst.Unconditional.CompactCompositionCoverage
