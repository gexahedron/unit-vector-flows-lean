module

public import JainFirst.Unconditional.FixedContinuationCoverage.Choose
public import JainFirst.Unconditional.MovingChainMaps.Coherent
public import JainFirst.Unconditional.ContinuationNativeContinuity.CoherentAdapter
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-! Simultaneous continuity of the exact native corrections at every retained member. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingChainMaps

open JainFirst.Unconditional.FixedContinuationCoverage
  JainFirst.Unconditional.ContinuationNativeContinuity

open JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness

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
  {phase : ∀ i, ∀ R : Ici (T i).start, framedSource (T i) R →L[ℝ] ℝ}
  {A : ∀ i, FramedSliceInverse (T i) (phase i)} {hδ : 0 ≤ δ}

theorem coherent_supplied [Finite ι] [∀ i, (I i).Boundaryless] [∀ i, FiniteDimensional ℝ (Amb i)]
    [∀ i, FiniteDimensional ℝ (Feature i)]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ _i, ℝ → ℝ}
    (P : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {B : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (P i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (P i)) B hδ)
    (hc : ∀ i, ∀ a : Ici (T i).start, ∃ G : ContinuousWeightedSourceGaugeFamily
      (fun R : Ici (T i).start ↦ ((T i).frames R R.property).planes) a,
      ∀ hd : 0 ≤ δ, HasLocalGaugeNativeC1 (fun R : Ici (T i).start ↦
        (T i).frames R R.property) G hd) : ∀ i, Coherent (suppliedAt S i) := by
  obtain ⟨N,hN,hp,h⟩ := FiniteFramedCorrections.exists_common_physicalPhase_continuity P S
  have hc' := continuous_nativeMap_of_coherentCorrections P S hN hp (by
    intro i a
    obtain ⟨G,hG⟩ := hc i (neckRayInclusion ((P i).start_le.trans (hp i)) a)
    exact ⟨G,hG hδ,h i a G (hG hδ)⟩)
  intro i
  exact ⟨correctionAt_mem_original_region S i,N,hN,hc' i⟩

end JainFirst.Unconditional.MovingChainMaps
