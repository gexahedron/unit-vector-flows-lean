module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core

/-!
# Small-valued zeros of the same retained continuation family

The original coherent producer supplies the correction and sliced inverse.
`SuppliedCorrections` records only the fields used here: no uniqueness,
smallness of an unknown zero, residual decay or replacement frame is assumed.
The correction's original norm bound tends to zero; its exponential form is
not needed. The projected residual estimate and two absorption arguments
prove the missing value-uniqueness statement in the original completion.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingValueUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section Family

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}

/-- A projection of the original coherent correction data on the supplied
retained frames. All states, inverses and phases are supplied; this record
does not choose or construct a correction family. -/
structure SuppliedCorrections
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) where
  threshold : ℝ
  start_le : T.start ≤ threshold
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  phase : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ (T.frames R (start_le.trans hR)).planes 4 →L[ℝ] ℝ
  inverse : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripLp (E := X) 4 →L[ℝ] StripW1p δ (T.frames R (start_le.trans hR)).planes 4
  derivative_comp_inverse : ∀ R hR,
    (fderiv ℝ (T.frames R (start_le.trans hR)).sectionMap 0).comp (inverse R hR) =
      ContinuousLinearMap.id ℝ (StripLp (E := X) 4)
  norm_inverse_le : ∀ R hR, ‖inverse R hR‖ ≤ inverseBound
  inverse_range : ∀ R hR, (inverse R hR).range = (phase R hR).ker
  correction : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ (T.frames R (start_le.trans hR)).planes 4
  correction_range : ∀ R hR, correction R hR ∈ (inverse R hR).range
  correction_zero : ∀ R hR,
    (T.frames R (start_le.trans hR)).sectionMap (correction R hR) = 0
  normBound : ℝ → ℝ
  normBound_tendsto : Tendsto normBound atTop (𝓝 0)
  correction_norm_le : ∀ R hR, ‖correction R hR‖ ≤ normBound R

variable {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}

/-- The literal original value-uniqueness conclusion after a threshold.
The unknown state is assumed small only in its continuous coordinate values. -/
def ValueUniqueAfter (S : SuppliedCorrections T) (ν N : ℝ) : Prop :=
  ∀ (R : ℝ) (hR : S.threshold ≤ R), N ≤ R →
    ∀ y : StripW1p δ (T.frames R (S.start_le.trans hR)).planes 4,
      y ∈ (T.frames R (S.start_le.trans hR)).tube.region →
      y ∈ (S.phase R hR).ker →
      (T.frames R (S.start_le.trans hR)).sectionMap y = 0 →
      ‖(T.frames R (S.start_le.trans hR)).tube.fullBoundedValue y‖ ≤ ν →
      y = S.correction R hR

/-- Decreasing the value tolerance and increasing the threshold preserves
the conclusion without changing any supplied witness. -/
theorem ValueUniqueAfter.mono {S : SuppliedCorrections T} {ν N ν' N' : ℝ}
    (h : ValueUniqueAfter S ν N) (hν : ν' ≤ ν) (hN : N ≤ N') :
    ValueUniqueAfter S ν' N' := by
  intro R hR hNR y hy hyPhase hyZero hyValue
  exact h R hR (hN.trans hNR) y hy hyPhase hyZero (hyValue.trans hν)

/-- Every small-valued sliced zero equals the same supplied correction.
Only the threshold increases. The proof derives source-norm smallness
and uniqueness, rather than requesting either as a premise. -/
theorem exists_value_uniqueness (S : SuppliedCorrections T) (hδ : 0 ≤ δ) :
    ∃ ν > (0 : ℝ), ∃ N ≥ S.threshold, ValueUniqueAfter S ν N := by
  let B := familyRemainderBound T hδ
  let A := S.inverseBound
  have hA : 0 < A := S.inverseBound_pos
  have hC : 0 ≤ B.constant := B.constant_nonneg
  obtain ⟨ν, hν, hAbsorb⟩ := exists_fixed_value_absorption
    (K := K) (δ := δ) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := input) (output := output) T.coefficients hA
  let r : ℝ := min B.radius (1 / (2 * A * B.constant + 1))
  have hden : 0 < 2 * A * B.constant + 1 := by
    positivity
  have hr : 0 < r := lt_min B.radius_pos (by positivity)
  have hrρ : r ≤ B.radius := min_le_left _ _
  have hsmall : 2 * A * B.constant * r < 1 := by
    calc
      2 * A * B.constant * r ≤
          2 * A * B.constant * (1 / (2 * A * B.constant + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < 1 := by
        rw [mul_one_div]
        exact (div_lt_one hden).mpr (by linarith)
  have hProjected : Tendsto
      (fun R : ℝ ↦ 2 * (S.normBound R + A * B.constant * (S.normBound R) ^ 2))
      atTop (𝓝 0) := by
    simpa using (S.normBound_tendsto.add
      ((S.normBound_tendsto.pow 2).const_mul (A * B.constant))).const_mul 2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (S.normBound_tendsto.eventually (gt_mem_nhds hr))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hProjected.eventually (gt_mem_nhds hr))
  refine ⟨ν, hν, max S.threshold (max N₁ N₂), le_max_left _ _, ?_⟩
  intro R hR hNR y hy hyPhase hyZero hyValue
  have hN₁R : N₁ ≤ R := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hNR)
  have hN₂R : N₂ ≤ R := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hNR)
  have hxNorm : ‖S.correction R hR‖ ≤ r :=
    (S.correction_norm_le R hR).trans (hN₁ R hN₁R).le
  have hyRange : y ∈ (S.inverse R hR).range :=
    (S.inverse_range R hR).symm.le hyPhase
  have hquad := (B.estimate R (S.start_le.trans hR)).2
  have hcentre := norm_inverse_centre_le_of_quadratic
    (T.frames R (S.start_le.trans hR)).sectionMap
    (fderiv ℝ (T.frames R (S.start_le.trans hR)).sectionMap 0)
    (S.inverse R hR) (S.derivative_comp_inverse R hR)
    hA.le (S.norm_inverse_le R hR) B.radius_pos.le hquad
    (mem_closedBall_zero_iff.mpr (hxNorm.trans hrρ))
    (S.correction_range R hR) (S.correction_zero R hR)
  have hboundNonneg : 0 ≤ S.normBound R :=
    (norm_nonneg _).trans (S.correction_norm_le R hR)
  have hsq : ‖S.correction R hR‖ ^ 2 ≤ (S.normBound R) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (S.correction_norm_le R hR))
      (add_nonneg hboundNonneg (norm_nonneg (S.correction R hR)))]
  have hcentreBound : ‖S.inverse R hR ((T.frames R (S.start_le.trans hR)).sectionMap 0)‖ ≤
      S.normBound R + A * B.constant * (S.normBound R) ^ 2 :=
    hcentre.trans (add_le_add (S.correction_norm_le R hR)
      (mul_le_mul_of_nonneg_left hsq (by positivity)))
  have hyNorm : ‖y‖ ≤ r := by
    calc
      ‖y‖ ≤ 2 * ‖S.inverse R hR ((T.frames R (S.start_le.trans hR)).sectionMap 0)‖ :=
        hAbsorb (preglue R) (T.frames R (S.start_le.trans hR))
          (S.inverse R hR) (S.derivative_comp_inverse R hR)
          (S.norm_inverse_le R hR) y hy hyRange hyZero hyValue
      _ ≤ 2 * (S.normBound R + A * B.constant * (S.normBound R) ^ 2) :=
        mul_le_mul_of_nonneg_left hcentreBound (by norm_num)
      _ ≤ r := (hN₂ R hN₂R).le
  exact eq_of_zeros_mem_range_of_quadratic
    (T.frames R (S.start_le.trans hR)).sectionMap
    (fderiv ℝ (T.frames R (S.start_le.trans hR)).sectionMap 0)
    (S.inverse R hR) (S.derivative_comp_inverse R hR)
    hA.le B.constant_nonneg (S.norm_inverse_le R hR) hrρ hsmall hquad
    hyNorm hxNorm hyRange (S.correction_range R hR) hyZero (S.correction_zero R hR)

/-- The per-family contract quantifies arbitrary supplied original
corrections, including any subsequently constructed coherent producer. -/
def FamilyValueUniqueness
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) : Prop :=
  ∀ S : SuppliedCorrections T,
    ∃ ν > (0 : ℝ), ∃ N ≥ S.threshold, ValueUniqueAfter S ν N

/-- The same-family value-uniqueness contract at the unchanged weight. -/
theorem familyValueUniqueness
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (hδ : 0 ≤ δ) : FamilyValueUniqueness T :=
  fun S ↦ exists_value_uniqueness S hδ

end Family

/-- A finite family of tolerances and thresholds admits common constants.
This applies to heterogeneous retained sources because it only combines
already established predicates, without identifying or changing them. -/
theorem exists_common_constants {ι : Type*} [Finite ι]
    (threshold : ι → ℝ) (P : ι → ℝ → ℝ → Prop)
    (hmono : ∀ i ν N ν' N', ν' ≤ ν → N ≤ N' → P i ν N → P i ν' N')
    (h : ∀ i, ∃ ν > (0 : ℝ), ∃ N ≥ threshold i, P i ν N) :
    ∃ ν > (0 : ℝ), ∃ N : ℝ, ∀ i, threshold i ≤ N ∧ P i ν N := by
  choose ν hν N hN hP using h
  obtain ⟨N₀, hN₀⟩ := exists_le_of_finite N
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, N₀, fun i ↦ (IsEmpty.false i).elim⟩
  · cases nonempty_fintype ι
    refine ⟨Finset.univ.inf' Finset.univ_nonempty ν,
      (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hν i), N₀, fun i ↦ ?_⟩
    exact ⟨(hN i).trans (hN₀ i), hmono i (ν i) (N i) _ N₀
      (Finset.inf'_le _ (Finset.mem_univ i)) (hN₀ i) (hP i)⟩

end JainFirst.Unconditional.ContinuationBreakingValueUniqueness
