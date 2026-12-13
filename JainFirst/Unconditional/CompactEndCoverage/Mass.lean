module
public import JainFirst.Unconditional.CompactEndCoverage.Away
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

/-! Pointwise density convergence and exhaustion leave only the full chord set away from both compact levels. -/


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

local instance compactMassMassFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactMassMassDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactMassMassDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactMassMassJetProper : ProperSpace Jet := by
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


theorem compact_near_ends (hl : IsCompact R.lower) (hu : IsCompact R.upper)
    (m : NondegenerateEnd R.base R.lower R.upper)
    {d : ℝ} (hd : 0 < d) (hp : query R d)
    {t : ℝ} (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (ht : Tendsto T atTop (𝓝 t))
    {i o i' o' x y : R.Outer}
    (v : ∀ n, Relative R (T n) i o) (w : Relative R t i' o') (u : Strip R.base x y)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atBot ∨ Tendsto a atTop atTop)
    (hc : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) (fun _ ↦ 0) w.map)
    (hauto : SmoothReading (I := Iₛ) (fun n ↦ (v n).map) a u.map)
    (henergy : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (w.energy + u.toContinuation.energy))) :
    ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      B ≤ |s| → B ≤ |s-a n| → ∃ p ∈ paths R, dist (slice (v n) s) p < ε := by
  let centres (j : Bool) (n : ℕ) := if j then a n else 0
  have hsel : Selects T centres := by
    intro σ hmono q hq
    exact selects_finite ht σ hmono q (fun _ ↦ hq false)
  have he : Tendsto (fun n ↦ |a n|) atTop atTop := by
    rcases ha with h|h
    · exact tendsto_atTop_mono (fun n ↦ neg_le_abs (a n)) (tendsto_neg_atBot_atTop.comp h)
    · exact tendsto_atTop_mono (fun n ↦ le_abs_self _) h
  have hsep : ∀ j k, j ≠ k → Tendsto (fun n ↦ |centres j n - centres k n|) atTop atTop := by
    rintro (_|_) (_|_) h <;> try exact (h rfl).elim
    · simpa only [centres,Bool.false_eq_true,↓reduceIte,zero_sub,abs_neg] using he
    · simpa only [centres,Bool.false_eq_true,↓reduceIte,sub_zero] using he
  let b : Bool → Point → ℝ
    | false => continuationDensity (R.datum t) w.map
    | true => continuationDensity (ContinuationData.ofStripData R.base) u.map
  have hi : ∀ k, IntegrableOn (b k) S₀ := by
    rintro (_|_)
    · exact continuationDensity_integrable_closed w
    · exact continuationDensity_integrable_closed u.toContinuation
  have hj : ∀ k, ∀ q ∈ openStrip,
      Tendsto (fun n ↦ continuationDensity (R.datum (T n)) (v n).map
        (q+(centres k n,0))) atTop (𝓝 (b k q)) := by
    intro k q hq
    cases k
    · have hEx := finite_limit R.forward R.reverse R.bf R.br R.c ht
        (show Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
      rw [translated_zero] at hEx
      exact density_of_limit («D» := atData ∘ T) (low := lowSeq)
        (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) hND v hEx w hc hq
    · have hEx := exterior_limit R.forward R.reverse R.bf R.br R.c (s := a) hT (by
        rcases ha with h|h
        · left
          refine tendsto_atBot.2 fun r ↦ ?_
          filter_upwards [h.eventually (eventually_le_atBot (r-(t+1))),
            ht.eventually (gt_mem_nhds (lt_add_one t))] with n hn hm
          linarith
        · right
          refine tendsto_atTop.2 fun r ↦ ?_
          filter_upwards [h.eventually (eventually_ge_atTop (r+(t+1))),
            ht.eventually (gt_mem_nhds (lt_add_one t))] with n hn hm
          linarith)
      exact density_of_limit («D» := atData ∘ T) (low := lowSeq)
        (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) hND v hEx u.toContinuation hauto hq
  have hE := two_exhaust («D» := atData ∘ T) (lower := lowSeq)
    (x := i.val) (y := o.val) v centres hsep hi hj (by
      rw [show (∫ q in S₀, b false q) = w.energy from continuation_integral_closed_eq_energy w,
          show (∫ q in S₀, b true q) = u.toContinuation.energy from
            continuation_integral_closed_eq_energy u.toContinuation]
      exact henergy)
  obtain ⟨K,hK⟩ := henergy.bddAbove_range
  have hn := away_from_pair hl hu m hd hp (i := i) (o := o) centres T hsel hT v
    (B := K) (fun n ↦ hK (mem_range_self n)) hE
  intro ε hε
  obtain ⟨r,hr⟩ := hn ε hε
  refine ⟨r,?_⟩
  filter_upwards [hr] with n hn' q h₁ h₂
  apply hn' q
  rintro (_|_)
  · change r ≤ |q-0|
    rwa [sub_zero]
  · exact h₂

end JainFirst.Unconditional.CompactEndCoverage
