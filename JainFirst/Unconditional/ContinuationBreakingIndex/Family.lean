module

public import JainFirst.Unconditional.ContinuationBreakingIndex.Framed
public import JainFirst.Unconditional.ContinuationBreakingIndex.Uniform

/-! # Index one on a common later neck

The phase, normalized inverse and exponential correction bound belong to the
supplied original `BreakingFrameFamily`. Every state and frame is retained;
only the neck threshold increases.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {preglue : ℝ → C(ChordInterval × ChordInterval, M)}

/-- Full index one at every sufficiently long-neck correction in the
original completed equation, without choosing any new corrected state. -/
theorem exists_framed_family_index_one_neck
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ)
    (phase : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4 →L[ℝ] ℝ)
    (hPhase : ∀ r, Surjective (phase r))
    (Q : ∀ r : Ici T.start, (phase r).ker ≃L[ℝ] StripLp (E := X) 4)
    (hQ : ∀ r, ∀ v : (phase r).ker,
      (fderiv ℝ (T.frames r.val r.property).sectionMap 0) v.val = Q r v)
    (x : ∀ r : Ici T.start, StripW1p δ (T.frames r.val r.property).planes 4)
    {bound κ C₀ : ℝ}
    (hBound : ∀ r, ‖(phase r).ker.subtypeL.comp (Q r).symm.toContinuousLinearMap‖ ≤ bound)
    (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (hCorrection : ∀ r, ‖x r‖ ≤ C₀ * Real.exp (-κ * r.val)) :
    ∃ N : ℝ, T.start ≤ N ∧ ∀ r : Ici T.start, N ≤ r.val →
      (fderiv ℝ (T.frames r.val r.property).sectionMap (x r)).IsFredholm ∧
      (fderiv ℝ (T.frames r.val r.property).sectionMap (x r)).index = 1 := by
  have hBound₀ : 0 ≤ bound :=
    (norm_nonneg ((phase ⟨T.start, le_rfl⟩).ker.subtypeL.comp
      (Q ⟨T.start, le_rfl⟩).symm.toContinuousLinearMap)).trans
      (hBound ⟨T.start, le_rfl⟩)
  let C := fixedRemainderConstant T.coefficients hδ
  have hC : 0 ≤ C := fixedRemainderConstant_nonneg T.coefficients hδ
  have hq : 0 ≤ bound * (2 * C) := mul_nonneg hBound₀ (mul_nonneg (by norm_num) hC)
  have hScalar (R : ℝ) :
      ‖C₀ * Real.exp (-κ * R)‖ = C₀ * Real.exp (-κ * R) :=
    Real.norm_of_nonneg (mul_nonneg hC₀ (Real.exp_pos _).le)
  obtain ⟨N, hN, hTail⟩ := exists_uniform_small_neck
    (ι := Unit) (X := fun _ _ ↦ ℝ) (fun _ R ↦ C₀ * Real.exp (-κ * R))
    T.start κ C₀ (fixedRemainderRadius T.coefficients hδ) (bound * (2 * C))
    hκ (fixedRemainderRadius_pos T.coefficients hδ) hq
    (fun _ R _ ↦ (hScalar R).le)
  refine ⟨N, hN, fun r hr ↦ ?_⟩
  have hSmall := hTail () r.val hr
  rw [hScalar r.val] at hSmall
  apply framedSection_index_one_of_small_state (T.frames r.val r.property) hδ
    (phase r) (hPhase r) (Q r) (hQ r) (hBound r)
  · exact (hCorrection r).trans_lt hSmall.1
  · have h := (mul_le_mul_of_nonneg_left (hCorrection r) hq).trans_lt hSmall.2
    simpa only [C, mul_assoc] using h

/-- A finite collection of original index tails has one common later
neck, without changing any of the families or their corrections. -/
theorem exists_common_index_neck_of_finite
    {ι : Type*} [Finite ι] (start : ℝ) (P : ι → ℝ → Prop)
    (hTail : ∀ i, ∃ N : ℝ, ∀ R, N ≤ R → P i R) :
    ∃ N : ℝ, start ≤ N ∧ ∀ i R, N ≤ R → P i R := by
  choose neck hNeck using hTail
  obtain ⟨N, hN⟩ := exists_le_of_finite neck
  refine ⟨max start N, le_max_left _ _, fun i R hR ↦ ?_⟩
  exact hNeck i R ((hN i).trans ((le_max_right _ _).trans hR))

end JainFirst.Unconditional.ContinuationBreakingIndex
