module

public import JainFirst.Unconditional.FixedContinuationInverse.Bound
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-! One bound and one length for an arbitrary finite collection of the retained comparisons, allowing different targets. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {ι : Type} {X H M Amb Feature : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, FiniteDimensional ℝ (X i)]
  [∀ i, TopologicalSpace (H i)] {I : ∀ i, ModelWithCorners ℝ (X i) (H i)}
  [∀ i, MetricSpace (M i)] [∀ i, ChartedSpace (H i) (M i)]
  [∀ i, IsManifold (I i) ∞ (M i)]
  [∀ i, NormedAddCommGroup (Amb i)] [∀ i, NormedSpace ℝ (Amb i)]
  [∀ i, NormedAddCommGroup (Feature i)] [∀ i, NormedSpace ℝ (Feature i)]
  [∀ i, ProperSpace (Feature i × (Point →L[ℝ] Feature i))]
  {form : ∀ i, SmoothTwoForm (I i) (M i)}
  {K : ∀ i, ContinuationData (form i)} {δ : ℝ}
  {lower upper : ∀ i, ChordInterval → Set (M i)}
  {lowerBrane upperBrane : ∀ i, ChordInterval → BraneData (I i) (M i)}
  {incl : ∀ i, SmoothEmbedding (I i) 𝓘(ℝ, Amb i) ∞ (M i) (Amb i)}
  {input output : ∀ i, C(ChordInterval, M i)}
  {preglue : ∀ i, ℝ → C(Square, M i)}
  {T : ∀ i, BreakingFrameFamily (incl i) (Feature i) (K i) δ
    (lower i) (upper i) (lowerBrane i) (upperBrane i) (input i) (output i) (preglue i)}
  {hδ : 0 ≤ δ}

theorem common_inverse_bound [Finite ι] [∀ i, (I i).Boundaryless] [∀ i, FiniteDimensional ℝ (Amb i)]
    [∀ i, FiniteDimensional ℝ (Feature i)]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} (side : ι → Bool)
    (P : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (breakingShift (side i)) hδ)
    (h : ∀ i, ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T i) (side := side i) (P i) B R) :
    ∃ B > (0 : ℝ), ∃ N ≥ (4:ℝ), ∀ R ≥ N, ∀ i,
      InverseAt (T := T i) (side := side i) (P i) B R := by
  choose b _ hb using h
  have hB : ∀ᶠ B in atTop, ∀ i, b i ≤ B := eventually_all.mpr fun i ↦ eventually_ge_atTop (b i)
  obtain ⟨B,hpos,hB⟩ := ((eventually_gt_atTop (0:ℝ)).and hB).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (4:ℝ)).and (eventually_all.mpr hb))
  exact ⟨B,hpos,N,(hN N le_rfl).1,fun R hR i ↦ inverse_mono (T := T i) (side := side i)
    (P i) (hB i) ((hN R hR).2 i)⟩

end JainFirst.Unconditional.FixedContinuationInverse
