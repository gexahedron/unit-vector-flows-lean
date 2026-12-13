module

public import JainFirst.Unconditional.FixedContinuationCoverage.Capture
public import JainFirst.Unconditional.ContinuationPhaseNormalization.Native

/-! Choose the later lengths by the retained physical test, moving only the escaping component. -/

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
  JainFirst.Unconditional.ContinuationPhaseNormalization

def signedShift (side : Bool) (R : ℝ) : ℝ := if side then -R else R

theorem normalized_necks {planes : Bool → ℝ → Submodule ℝ X}
    {tube : SpatialStripTube I (M := M) δ planes} {a₀ : ℝ}
    (p : OriginalReferencePhase u tube a₀) (side : Bool)
    (w : ℕ → C(Square,M)) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (if side then atTop else atBot))
    (hread : CompactReading w a u.map) :
    ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, p.phase (shiftedPhysicalMap (signedShift side (R n)) (w n)) = 0 := by
  cases side
  · obtain ⟨R,hR,he,hphase,_⟩ := exists_reference_negative_necks
      tube p.test.cutoff p.test.smooth p.test.compact p.test.interior
      p.test.covector p.chart p.chart_source p.chart_graph u a₀
      (fun z hz ↦ p.centre_tube (p.test_support hz)) p.normalized w a ha hread
    exact ⟨R,hR,he,hphase.mono fun _ h ↦ h.2.2⟩
  · obtain ⟨R,hR,he,hphase,_⟩ := exists_reference_positive_necks
      tube p.test.cutoff p.test.smooth p.test.compact p.test.interior
      p.test.covector p.chart p.chart_source p.chart_graph u a₀
      (fun z hz ↦ p.centre_tube (p.test_support hz)) p.normalized w a ha hread
    exact ⟨R,hR,he,hphase.mono fun _ h ↦ h.2.2⟩

end JainFirst.Unconditional.FixedContinuationCoverage
