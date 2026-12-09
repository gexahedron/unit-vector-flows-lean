module

public import JainFirst.StripGluingInverse
public import JainFirst.StripGluingNewton
import all JainFirst.StripGluingNewton

/-!
# Dependence of the native gluing correction on parameters

A Neumann correction of an approximate inverse has an explicit formula. In fixed
Banach coordinates that formula is continuous whenever the operator and approximate
inverse are continuous. The nonlinear correction is continuous as well, even though
its right-inverse slice moves with the parameter. The proof estimates two different
Picard fixed points, rather than assuming continuity of a chosen solution.

These are analytic results for use after trivializing the native completions. They
do not construct the weighted native charts, their trivializations, or an inverse
gluing map from a Gromov neighbourhood.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Floer.V5.NativeGluing

variable {B Y P : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual Neumann correction, defined without choosing a right inverse at each parameter. -/
def neumannRightInverse (L : B →L[ℝ] Y) (S : Y →L[ℝ] B) : Y →L[ℝ] B :=
  S.comp (Ring.inverse (L.comp S))

/-- The explicit Neumann formula is a right inverse and has the usual geometric-series bound. -/
theorem neumannRightInverse_spec [CompleteSpace Y] (L : B →L[ℝ] Y) (S : Y →L[ℝ] B)
    (h : ‖L.comp S - ContinuousLinearMap.id ℝ Y‖ < 1) :
    L.comp (neumannRightInverse L S) = ContinuousLinearMap.id ℝ Y ∧
      ‖neumannRightInverse L S‖ ≤
        ‖S‖ * (1 - ‖L.comp S - ContinuousLinearMap.id ℝ Y‖)⁻¹ := by
  let t : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - L.comp S
  have ht : ‖t‖ < 1 := by simpa only [t, norm_sub_rev] using h
  let U := Units.oneSub t ht
  have hU : (U : Y →L[ℝ] Y) = L.comp S := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have heq : neumannRightInverse L S = S.comp ((U⁻¹ : (Y →L[ℝ] Y)ˣ) : Y →L[ℝ] Y) := by
    rw [neumannRightInverse, ← hU, Ring.inverse_unit]
  refine ⟨?_, ?_⟩
  · rw [heq, ← ContinuousLinearMap.comp_assoc, ← hU,
      ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]
  · have hinv : ‖Ring.inverse (1 - t)‖ ≤
        ‖(1 : Y →L[ℝ] Y)‖ - 1 + (1 - ‖t‖)⁻¹ := by
      rw [NormedRing.inverse_one_sub t ht]
      exact tsum_geometric_le_of_norm_lt_one t ht
    have h1 : ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    have hnorm : ‖Ring.inverse (L.comp S)‖ ≤
        (1 - ‖L.comp S - ContinuousLinearMap.id ℝ Y‖)⁻¹ := by
      have he : (1 : Y →L[ℝ] Y) - t = L.comp S := by
        simp only [t, ContinuousLinearMap.one_def, sub_sub_cancel]
      rw [he] at hinv
      have hn : ‖t‖ = ‖L.comp S - ContinuousLinearMap.id ℝ Y‖ := norm_sub_rev _ _
      rw [hn] at hinv
      linarith
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- At defect at most one half, this same continuously defined inverse has norm at most
twice the approximate inverse norm. -/
theorem neumannRightInverse_norm_le [CompleteSpace Y] (L : B →L[ℝ] Y)
    (S : Y →L[ℝ] B) (h : ‖L.comp S - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2) :
    ‖neumannRightInverse L S‖ ≤ 2 * ‖S‖ := by
  have hb := (neumannRightInverse_spec L S (by linarith)).2
  have hi : (1 - ‖L.comp S - ContinuousLinearMap.id ℝ Y‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg S)])

/-- Continuity of the operator and approximate inverse proves continuity of the corrected
right inverse. A separate continuity premise for a pointwise choice of inverse is unnecessary. -/
theorem continuousAt_neumannRightInverse [CompleteSpace Y] [TopologicalSpace P]
    {L : P → B →L[ℝ] Y} {S : P → Y →L[ℝ] B} {p : P}
    (hL : ContinuousAt L p) (hS : ContinuousAt S p)
    (h : ‖(L p).comp (S p) - ContinuousLinearMap.id ℝ Y‖ < 1) :
    ContinuousAt (fun q ↦ neumannRightInverse (L q) (S q)) p := by
  let t : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - (L p).comp (S p)
  have ht : ‖t‖ < 1 := by simpa only [t, norm_sub_rev] using h
  let U := Units.oneSub t ht
  have hU : (U : Y →L[ℝ] Y) = (L p).comp (S p) := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hi := NormedRing.inverse_continuousAt U
  rw [hU] at hi
  have hcomp : ContinuousAt (fun q ↦ (L q).comp (S q)) p := hL.clm_comp hS
  have hinv : ContinuousAt (fun q ↦ Ring.inverse ((L q).comp (S q))) p :=
    hi.comp (f := fun q : P ↦ (L q).comp (S q)) hcomp
  exact hS.clm_comp hinv

/-- A zero in the actual right-inverse range is a Picard fixed point. This also applies
when the range changes with a gluing parameter. -/
theorem picardMap_eq_of_zero_in_range (f : B → Y) (L : B →L[ℝ] Y)
    (Q : Y →L[ℝ] B) (hLQ : L.comp Q = ContinuousLinearMap.id ℝ Y)
    {b : B} (hb : b ∈ Q.range) (hf : f b = 0) : StripGluing.picardMap f L Q b = b := by
  obtain ⟨y, rfl⟩ := hb
  have hLy : L (Q y) = y := DFunLike.congr_fun hLQ y
  simp only [StripGluing.picardMap, StripGluing.remainder, hf, zero_sub,
    map_add, map_sub, map_neg]
  convert congrArg Q hLy using 1; abel

/-- Uniform quadratic estimates control two corrections even if their slices differ.
Only the first Picard map needs the contraction estimate. -/
theorem norm_sub_le_twice_picard_error
    {f g : B → Y} {L M : B →L[ℝ] Y} {Q T : Y →L[ℝ] B} {H C r : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ H) (hsmall : 4 * H * C * r ≤ 1)
    (hquad : ∀ b ∈ closedBall (0 : B) r, ∀ c ∈ closedBall (0 : B) r,
      ‖StripGluing.remainder f L b - StripGluing.remainder f L c‖ ≤
        C * (‖b‖ + ‖c‖) * ‖b - c‖)
    {b c : B} (hb : b ∈ closedBall (0 : B) r) (hc : c ∈ closedBall (0 : B) r)
    (hbfix : StripGluing.picardMap f L Q b = b)
    (hcfix : StripGluing.picardMap g M T c = c) :
    ‖b - c‖ ≤ 2 * ‖StripGluing.picardMap f L Q c - StripGluing.picardMap g M T c‖ := by
  have hl := StripGluing.picardMap_lipschitz hH hC hQ hsmall hquad hb hc
  have ht := norm_sub_le_norm_sub_add_norm_sub (StripGluing.picardMap f L Q b)
    (StripGluing.picardMap f L Q c) (StripGluing.picardMap g M T c)
  rw [hbfix, hcfix] at ht
  rw [hbfix] at hl
  rw [hcfix]
  linarith

/-- Continuity of the section, linearization and inverse at the limiting correction proves
continuity of any family of small slice zeros. No continuity of the zeros is a premise. -/
theorem continuousWithinAt_slice_zeros [TopologicalSpace P]
    (f : P → B → Y) (L : P → B →L[ℝ] Y) (Q : P → Y →L[ℝ] B)
    (b : P → B) (U : Set P) {p : P} {H C r : ℝ} (hp : p ∈ U)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hsmall : 4 * H * C * r ≤ 1)
    (hLQ : ∀ q ∈ U, (L q).comp (Q q) = ContinuousLinearMap.id ℝ Y)
    (hQ : ∀ q ∈ U, ‖Q q‖ ≤ H)
    (hquad : ∀ q ∈ U, ∀ c ∈ closedBall (0 : B) r, ∀ d ∈ closedBall (0 : B) r,
      ‖StripGluing.remainder (f q) (L q) c - StripGluing.remainder (f q) (L q) d‖ ≤
        C * (‖c‖ + ‖d‖) * ‖c - d‖)
    (hb : ∀ q ∈ U, b q ∈ closedBall (0 : B) r ∧ b q ∈ (Q q).range ∧ f q (b q) = 0)
    (hf : ContinuousWithinAt (fun q ↦ f q (b p)) U p)
    (hL : ContinuousWithinAt L U p) (hQc : ContinuousWithinAt Q U p) :
    ContinuousWithinAt b U p := by
  have hfix q (hq : q ∈ U) : StripGluing.picardMap (f q) (L q) (Q q) (b q) = b q :=
    picardMap_eq_of_zero_in_range (f q) (L q) (Q q) (hLQ q hq) (hb q hq).2.1
      (hb q hq).2.2
  have hpic : ContinuousWithinAt
      (fun q ↦ StripGluing.picardMap (f q) (L q) (Q q) (b p)) U p := by
    have heq q : f q 0 + StripGluing.remainder (f q) (L q) (b p) =
        f q (b p) - L q (b p) := by
      unfold StripGluing.remainder
      abel
    simp only [StripGluing.picardMap, heq]
    exact (hQc.clm_apply (hf.sub (hL.clm_apply continuousWithinAt_const))).neg
  have herr : Tendsto (fun q ↦ 2 *
      ‖StripGluing.picardMap (f q) (L q) (Q q) (b p) - b p‖) (𝓝[U] p) (𝓝 0) := by
    have h := ((hpic.sub_const (b p)).norm.const_mul 2)
    simpa only [hfix p hp, sub_self, norm_zero, mul_zero] using h
  change Tendsto b (𝓝[U] p) (𝓝 (b p))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [self_mem_nhdsWithin] with q hq
  simpa only [hfix p hp] using norm_sub_le_twice_picard_error hH hC (hQ q hq)
    hsmall (hquad q hq) (hb q hq).1 (hb p hp).1 (hfix q hq) (hfix p hp)

/-- Newton's estimates construct a continuous family of corrections in moving slices.
The Banach coordinates, quadratic estimate and parameter continuity are explicit inputs. -/
theorem exists_continuous_slice_zeros [CompleteSpace B] [TopologicalSpace P]
    (f : P → B → Y) (L : P → B →L[ℝ] Y) (Q : P → Y →L[ℝ] B)
    (U : Set P) {H C r : ℝ} (hH : 0 ≤ H) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hsmall : 4 * H * C * r ≤ 1)
    (hLQ : ∀ p ∈ U, (L p).comp (Q p) = ContinuousLinearMap.id ℝ Y)
    (hQ : ∀ p ∈ U, ‖Q p‖ ≤ H)
    (hquad : ∀ p ∈ U, ∀ b ∈ closedBall (0 : B) r, ∀ c ∈ closedBall (0 : B) r,
      ‖StripGluing.remainder (f p) (L p) b - StripGluing.remainder (f p) (L p) c‖ ≤
        C * (‖b‖ + ‖c‖) * ‖b - c‖)
    (hdefect : ∀ p ∈ U, H * ‖f p 0‖ ≤ r / 2)
    (hf : ∀ b ∈ closedBall (0 : B) r, ContinuousOn (fun p ↦ f p b) U)
    (hLc : ContinuousOn L U) (hQc : ContinuousOn Q U) :
    ∃ b : P → B, ContinuousOn b U ∧ ∀ p ∈ U,
      b p ∈ closedBall (0 : B) r ∧ b p ∈ (Q p).range ∧ f p (b p) = 0 ∧
      ‖b p‖ ≤ 2 * H * ‖f p 0‖ ∧
      (∀ c ∈ closedBall (0 : B) r, c ∈ (Q p).range → f p c = 0 → c = b p) ∧
      Tendsto (fun k : ℕ ↦ (StripGluing.picardMap (f p) (L p) (Q p))^[k] 0)
        atTop (𝓝 (b p)) := by
  classical
  have hex p (hp : p ∈ U) := StripGluing.exists_unique_zero_in_slice
    (f p) (L p) (Q p) hH hC hr (hLQ p hp) (hQ p hp) (hquad p hp)
      hsmall (hdefect p hp)
  let b : P → B := fun p ↦ if hp : p ∈ U then (hex p hp).choose else 0
  have hb p (hp : p ∈ U) :
      b p ∈ closedBall (0 : B) r ∧ b p ∈ (Q p).range ∧ f p (b p) = 0 ∧
      ‖b p‖ ≤ 2 * H * ‖f p 0‖ ∧
      (∀ c ∈ closedBall (0 : B) r, c ∈ (Q p).range → f p c = 0 → c = b p) ∧
      Tendsto (fun k : ℕ ↦ (StripGluing.picardMap (f p) (L p) (Q p))^[k] 0)
        atTop (𝓝 (b p)) := by
    simpa only [b, dite_eq_left hp] using (hex p hp).choose_spec
  refine ⟨b, fun p hp ↦ ?_, hb⟩
  exact continuousWithinAt_slice_zeros f L Q b U hp hH hC hsmall hLQ hQ hquad
    (fun q hq ↦ ⟨(hb q hq).1, (hb q hq).2.1, (hb q hq).2.2.1⟩)
    (hf (b p) (hb p hp).1 p hp) (hLc p hp) (hQc p hp)

end JainFirst.Floer.V5.NativeGluing
