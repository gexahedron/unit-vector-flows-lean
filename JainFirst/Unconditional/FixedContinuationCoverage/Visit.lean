module

public import JainFirst.Unconditional.FixedContinuationCoverage.Return
public import JainFirst.Unconditional.ContinuationPreglueCloseness.OriginalConvergence

/-! Normalized preglue convergence forces eventual membership beyond every length. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationBreakingZeroReadback
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPhysicalPhase

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {u : Strip P x y} {hδ : 0 ≤ δ} {shift : ℝ → ℝ}

local notation "sliceAt" u:max T:max shift:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) shift hδ

open JainFirst.Unconditional.ContinuationLimitUniqueness

/-- The selected correction is used for every bound and at every term of the sequence. -/
def VisitsTail (S : SuppliedCorrections T)
    (v : ℕ → ContinuationStrip K lower upper input output) : Prop :=
  ∀ B : ℝ, ∀ᶠ n in atTop, ∃ R ≥ B, ∃ hr : S.threshold ≤ R, corrected S R hr = (v n).map

theorem visits_tail (side : Bool) (p : sliceAt u T (signedShift side) hδ)
    (S : SuppliedCorrections T) (hs : SameSlice p S) (hc : NearbyCoordinates T)
    (v : ℕ → ContinuationStrip K lower upper input output) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (if side then atTop else atBot))
    (hread : CompactReading (fun n ↦ (v n).map) a u.map)
    (hclose : ∀ R : ℕ → ℝ, Tendsto R atTop atTop →
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) →
      Tendsto (fun n ↦ dist (v n).map (preglue (R n))) atTop (𝓝 0)) :
    VisitsTail S v := by
  obtain ⟨R,hR,he,hphase⟩ := normalized_necks p.reference side _ a ha hread
  obtain ⟨ε,hε,hcap⟩ := capture_nearby p S hs hc
  intro B
  filter_upwards [hR.eventually (eventually_ge_atTop B),hR.eventually hcap,
    (hclose R hR he).eventually (gt_mem_nhds hε),hphase] with n hn hc' hd hp
  obtain ⟨hr,hh⟩ := hc'
  exact ⟨R n,hn,hr,hh (v n) hd hp⟩

end JainFirst.Unconditional.FixedContinuationCoverage
