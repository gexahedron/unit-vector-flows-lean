module

public import JainFirst.Unconditional.FixedContinuationCoverage.Capture
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-! Read a single member of the chosen finite correction family. The physical functional
is unchanged above its threshold, and the unknown is the very same state. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Unconditional.ContinuationPhysicalPhase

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

def suppliedAt (S : FiniteFramedCorrections T phase A hδ) (i : ι) :
    SuppliedCorrections (T i) where
  threshold := S.family.threshold
  start_le := S.frames_start_le_threshold i
  inverseBound := (A i).bound
  inverseBound_pos := (A i).bound_pos
  phase R hR := phase i ⟨R,(S.frames_start_le_threshold i).trans hR⟩
  inverse R hR := (A i).inverse ⟨R,(S.inverse_neck_le_threshold i).trans hR⟩
  derivative_comp_inverse R hR :=
    (A i).right_inverse ⟨R,(S.inverse_neck_le_threshold i).trans hR⟩
  norm_inverse_le R hR := (A i).norm_le ⟨R,(S.inverse_neck_le_threshold i).trans hR⟩
  inverse_range R hR := (A i).range_eq ⟨R,(S.inverse_neck_le_threshold i).trans hR⟩
  correction := S.correctionAt i
  correction_range R hR := (S.family.correction_spec
    ⟨i,⟨R,(S.inverse_neck_le_threshold i).trans hR⟩⟩ hR).2.2.2.1
  correction_zero R hR := S.correction_original_zero
    ⟨i,⟨R,(S.inverse_neck_le_threshold i).trans hR⟩⟩ hR
  normBound R := S.family.constant * Real.exp (-(S.family.rate * R))
  normBound_tendsto := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop S.family.rate_pos)).const_mul S.family.constant
  correction_norm_le R hR := (S.family.correction_spec
    ⟨i,⟨R,(S.inverse_neck_le_threshold i).trans hR⟩⟩ hR).2.2.2.2.2.1

theorem suppliedAt_phase [∀ i, (I i).Boundaryless] [∀ i, FiniteDimensional ℝ (Amb i)]
    [∀ i, FiniteDimensional ℝ (Feature i)]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ _i, ℝ → ℝ}
    (P : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    {B : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (P i))}
    (S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (P i)) B hδ)
    (i : ι) :
    SameSlice (P i) (suppliedAt S i) := by
  intro R hp _
  exact physicalPhaseExtension_on_ray (P i) ⟨R,hp⟩

end JainFirst.Unconditional.FixedContinuationCoverage
