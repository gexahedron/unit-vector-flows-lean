module

public import JainFirst.Unconditional.FixedContinuationCoverage.Paper
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseFinite

/-! Choose the corrections once, before the sequence or the requested bound, with precisely the given physical kernels. -/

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

theorem choose_covered [Finite ι] [∀ i, (I i).Boundaryless] [∀ i, FiniteDimensional ℝ (Amb i)]
    [∀ i, FiniteDimensional ℝ (Feature i)]
    {ordinary : ∀ i, StripData (form i)} {L₀ L₁ : ∀ i, Set (M i)}
    {x y : ∀ i, HamiltonianChord (ordinary i) (L₀ i) (L₁ i)}
    {u : ∀ i, Strip (ordinary i) (x i) (y i)} {shift : ∀ _i, ℝ → ℝ}
    (P : ∀ i, OriginalPhysicalPhaseSlice (u i)
      (fun R : Ici (T i).start ↦ ((T i).frames R.val R.property).tube) (shift i) hδ)
    (B : ∀ i, FramedSliceInverse (T i) (physicalPhaseExtension (P i)))
    (hResidual : ∀ i, ResidualDecay (T i))
    (d : ι → Bool) (w : ∀ i, C(ChordInterval × ChordInterval, M i)) (energy : ι → ℝ)
    (h : ∀ i (S : SuppliedCorrections (T i)), SameSlice (P i) S →
      Covers S (d i) (w i) (u i).map (energy i)) :
    ∃ S : FiniteFramedCorrections T (fun i ↦ physicalPhaseExtension (P i)) B hδ,
      ∀ i, Covers (suppliedAt S i) (d i) (w i) (u i).map (energy i) :=
  (nonempty_finiteFramedCorrections T (fun i ↦ physicalPhaseExtension (P i)) B hδ hResidual).elim
    (fun S ↦ ⟨S,fun i ↦ h i _ (suppliedAt_phase P S i)⟩)

end JainFirst.Unconditional.FixedContinuationCoverage
