module

public import JainFirst.Native.BlockFEnds
public import JainFirst.NativeInterface.Sobolev
public import JainFirst.GluingSpliceGapComparison
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# One small weight for all four block corners

The spectral estimates use the actual corner frames from `BlockFEnds`. Taking the
minimum of four positive bounds gives one positive bound for every corner, and hence
one admissible growing weight for both signed end conjugations. This is a quantitative
endpoint result, not a bounded inverse for the two-dimensional Sobolev strip operator.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.TiltedTorus
open scoped ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem transverse_corner_planes {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) : StripGluing.TransverseChordPlanes (fun _ ↦ 0)
      (lowerCornerPlane p) (upperCornerPlane p) := by
  apply (StripGluing.transverseChordPlanes_iff_disjoint_map continuous_const
    (lowerCornerPlane p) (upperCornerPlane p)).2
  simpa [show (1 : Module.End ℝ CornerCoordinates) = LinearMap.id from rfl] using
    (corner_planes_isCompl ht0 ht p).disjoint

/-- One corner admits a positive bound for both signs of every sufficiently small weight. -/
theorem exists_corner_weighted_spectralGap {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ gap > 0, ∀ δ : ℝ, |δ| ≤ gap / 2 → ∀ v : ℝ → CornerCoordinates,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
      (gap / 2) ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
        ∫ r in Icc (0 : ℝ) 1,
          ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r -
            δ • v r‖ ^ 2 :=
  StripGluing.exists_uniform_weighted_chord_spectralGap continuous_const continuous_const
    (transverse_corner_planes ht0 ht p)

/-- A single positive spectral bound works at all four corners and for both end signs. -/
theorem exists_uniform_corner_spectralGap {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ gap > 0, ∀ p : Corner t, ∀ δ : ℝ, |δ| ≤ gap → ∀ v : ℝ → CornerCoordinates,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
      gap ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
        ∫ r in Icc (0 : ℝ) 1,
          ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r -
            δ • v r‖ ^ 2 := by
  classical
  let : Finite (Corner t) := Nat.finite_of_card_ne_zero
    (by rw [card_vertex_inter ht0 ht]; norm_num)
  let := Fintype.ofFinite (Corner t)
  choose γ hγ hbound using exists_corner_weighted_spectralGap ht0 ht
  have hn : (Finset.univ : Finset (Corner t)).Nonempty :=
    ⟨⟨vertexPoint t ht false false, vertexPoint_mem t ht false false⟩, Finset.mem_univ _⟩
  let gap := Finset.univ.inf' hn (fun p ↦ γ p / 2)
  have hgap : 0 < gap := (Finset.lt_inf'_iff hn).2 fun p _ ↦ half_pos (hγ p)
  have hle (p : Corner t) : gap ≤ γ p / 2 :=
    Finset.inf'_le (fun p ↦ γ p / 2) (Finset.mem_univ p)
  refine ⟨gap, hgap, fun p δ hδ v hv hv₀ hv₁ ↦ ?_⟩
  have hi : 0 ≤ ∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hgap.le (hle p) 2) hi).trans
      (hbound p δ (hδ.trans (hle p)) v hv hv₀ hv₁)

/-- One weight satisfies the frozen admissibility condition and controls every signed
shift of at most that weight, at every corner of the vertex block. -/
theorem exists_admissible_corner_weight {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      ∀ p : Corner t, ∀ ε : ℝ, |ε| ≤ δ → ∀ v : ℝ → CornerCoordinates,
        ContDiffOn ℝ 1 v (Icc 0 1) →
        v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
        gap ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
          ∫ r in Icc (0 : ℝ) 1,
            ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r -
              ε • v r‖ ^ 2 := by
  obtain ⟨gap, hgap, hbound⟩ := exists_uniform_corner_spectralGap ht0 ht
  refine ⟨gap, gap / 2, ⟨half_pos hgap, half_lt_self hgap⟩, ?_⟩
  intro p ε hε
  exact hbound p ε (hε.trans (half_le_self hgap.le))

/-- Every sufficiently small signed shift has zero kernel on actual smooth chord paths.
This includes both boundary values, while the differential equation is needed only
in the open interval. It does not assert surjectivity of a completed strip operator. -/
theorem exists_uniform_corner_no_small_eigenvalues {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ δ > 0, ∀ p : Corner t, ∀ ε : ℝ, |ε| ≤ δ → ∀ v : ℝ → CornerCoordinates,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
      (∀ r ∈ Ioo (0 : ℝ) 1,
        Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r = ε • v r) →
      EqOn v 0 (Icc 0 1) := by
  obtain ⟨gap, δ, hδ, hbound⟩ := exists_admissible_corner_weight ht0 ht
  have hgap : 0 < gap := hδ.1.trans hδ.2
  refine ⟨δ, hδ.1, fun p ε hε v hv hv₀ hv₁ heq ↦ ?_⟩
  have hrhs : (∫ r in Icc (0 : ℝ) 1,
      ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r -
        ε • v r‖ ^ 2) = 0 := by
    rw [integral_Icc_eq_integral_Ioo]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    rw [heq r hr, sub_self, norm_zero, zero_pow two_ne_zero]
  have hint : (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) = 0 := by
    have hb := hbound p ε hε v hv hv₀ hv₁
    rw [hrhs] at hb
    exact le_antisymm (nonpos_of_mul_nonpos_right hb (sq_pos_of_pos hgap))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    have hn := (integral_eq_zero_iff_of_nonneg (fun r ↦ sq_nonneg ‖v r‖)
      (hv.continuousOn.norm.pow 2).integrableOn_Icc).1 hint
    filter_upwards [hn] with r hr
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).1 hr)
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae hv.continuousOn continuousOn_const

/-- The block at tilt one satisfies the frozen pair acceptance without any hypotheses. -/
theorem unitTilt_nondegeneratePair :
    NativeInterface.NondegeneratePair stripData
      (L₀ := vertexTorus 1) (L₁ := trine) (lowerTangent 1) upperTangent
      (fun _ p ↦ p) :=
  nondegeneratePair (by norm_num) (by norm_num)

/-- At tilt one the common weight and every corner estimate exist unconditionally. -/
theorem unitTilt_admissible_corner_weight :
    ∃ gap δ : ℝ, NativeInterface.AdmissibleWeight δ gap ∧
      ∀ p : Corner 1, ∀ ε : ℝ, |ε| ≤ δ → ∀ v : ℝ → CornerCoordinates,
        ContDiffOn ℝ 1 v (Icc 0 1) →
        v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
        gap ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
          ∫ r in Icc (0 : ℝ) 1,
            ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r -
              ε • v r‖ ^ 2 :=
  exists_admissible_corner_weight (by norm_num) (by norm_num)

end JainFirst.Native.Slice.Block
