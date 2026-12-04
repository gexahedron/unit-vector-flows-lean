module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource
import Mathlib.Tactic.NoncommRing

/-!
# Nearby bounded projections identify the original weighted trace domains

The algebraic transition of two idempotents works in the native normed
fibre, without an inner-product assumption. Uniform closeness and bounded
first jets produce a gauge on the entire strip and hence an equivalence
of the exact weighted completions.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

/-- The transition of bounded idempotents, expressed as a correction to
the identity. This formula applies in the original product norm. -/
@[expose] def projectionCorrection (p q : Endo) : Endo := (q - p) * (p + p - 1)

theorem projectionCorrection_transition (p q : Endo) (hp : p * p = p) :
    1 + projectionCorrection p q = q * p + (1 - q) * (1 - p) := by
  unfold projectionCorrection
  calc
    _ = q * p + (1 - q) * (1 - p) - (p * p - p) - (p * p - p) := by noncomm_ring
    _ = _ := by rw [hp,sub_self,sub_zero,sub_zero]

theorem projectionCorrection_intertwines (p q : Endo) (hp : p * p = p) (hq : q * q = q) :
    (1 + projectionCorrection p q) * p = q * (1 + projectionCorrection p q) := by
  rw [projectionCorrection_transition p q hp]
  have hL : (q * p + (1 - q) * (1 - p)) * p = q * p := by
    calc
      _ = q * (p * p) + (1 - q) * (p - p * p) := by noncomm_ring
      _ = _ := by rw [hp,sub_self,mul_zero,add_zero]
  have hR : q * (q * p + (1 - q) * (1 - p)) = q * p := by
    calc
      _ = (q * q) * p + (q - q * q) * (1 - p) := by noncomm_ring
      _ = _ := by rw [hq,sub_self,zero_mul,add_zero]
  exact hL.trans hR.symm

theorem norm_projectionCorrection_le (p q : Endo) {M : ℝ} (hp : ‖p‖ ≤ M) :
    ‖projectionCorrection p q‖ ≤ ‖q - p‖ * (2 * M + 1) := by
  have hB : ‖p + p - 1‖ ≤ 2 * M + 1 :=
    (norm_sub_le _ _).trans (by
      have h := norm_add_le p p
      have hi : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))

/-- The transition respects the exact ranges in both directions once
its norm estimate guarantees invertibility. -/
theorem projectionCorrection_maps_iff
    [CompleteSpace V]
    (P Q : Submodule ℝ V) (p q : Endo)
    (hp : p * p = p) (hq : q * q = q)
    (hP : ∀ v, p v = v ↔ v ∈ P) (hQ : ∀ v, q v = v ↔ v ∈ Q)
    (hSmall : ‖projectionCorrection p q‖ ≤ 1 / 2) (v : V) :
    (1 + projectionCorrection p q) v ∈ Q ↔ v ∈ P := by
  let S := 1 + projectionCorrection p q
  have hId : ((1 : Endo)).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V,rfl⟩
  have hIdInv : (1 : Endo).inverse = 1 :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
  have hIdNorm : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hInv : S.IsInvertible := hId.of_mul_norm_sub_lt
    (hIdInv ▸ hIdNorm) (by
      simpa only [one_mul,S,add_sub_cancel_left] using hSmall.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  have hInter : S (p v) = q (S v) :=
    DFunLike.congr_fun (projectionCorrection_intertwines p q hp hq) v
  rw [← hQ,← hP,← hInter]
  exact hInv.injective.eq_iff

/-- Bounded first derivatives of both projector fields give an explicit
bound for the first derivative of their correction. -/
theorem norm_deriv_projectionCorrection_le
    (p q : ℝ → Endo) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hpM : ∀ s, ‖p s‖ ≤ M) (hqM : ∀ s, ‖q s‖ ≤ M)
    (hpK : ∀ s, ‖deriv p s‖ ≤ K) (hqK : ∀ s, ‖deriv q s‖ ≤ K) (s : ℝ) :
    ‖deriv (fun s ↦ projectionCorrection (p s) (q s)) s‖ ≤ K * (8 * M + 2) := by
  have hd := ((hq s).hasDerivAt.sub (hp s).hasDerivAt).mul
    (((hp s).hasDerivAt.add (hp s).hasDerivAt).sub (hasDerivAt_const s (1 : Endo)))
  have hder : deriv (fun s ↦ projectionCorrection (p s) (q s)) s =
      (deriv q s - deriv p s) * (p s + p s - 1) +
        (q s - p s) * (deriv p s + deriv p s) := by
    simpa only [projectionCorrection,sub_zero,Pi.mul_def,Pi.sub_def,Pi.add_def] using hd.deriv
  have hA : ‖deriv q s - deriv p s‖ ≤ 2*K :=
    (norm_sub_le _ _).trans (by linarith [hqK s,hpK s])
  have hB : ‖p s + p s - 1‖ ≤ 2*M+1 := (norm_sub_le _ _).trans (by
    have h := norm_add_le (p s) (p s)
    have hi : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith [hpM s])
  have hC : ‖q s - p s‖ ≤ 2*M := (norm_sub_le _ _).trans (by linarith [hqM s,hpM s])
  have hD : ‖deriv p s + deriv p s‖ ≤ 2*K :=
    (norm_add_le _ _).trans (by linarith [hpK s])
  rw [hder]
  calc
    _ ≤ ‖deriv q s - deriv p s‖ * ‖p s + p s - 1‖ +
        ‖q s - p s‖ * ‖deriv p s + deriv p s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ (2*K)*(2*M+1)+(2*M)*(2*K) := add_le_add
      (mul_le_mul hA hB (norm_nonneg _) (by positivity))
      (mul_le_mul hC hD (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Nearby smooth bounded projections construct an equivalence of the
original weighted domains. All plane-mapping and inverse properties are
proved from idempotency, the range identities and the quantitative bound. -/
theorem exists_weightedSourceGauge_of_projections
    [CompleteSpace V]
    (P Q : Planes) (p q : Bool → ℝ → Endo)
    (hp : ∀ b, ContDiff ℝ ∞ (p b)) (hq : ∀ b, ContDiff ℝ ∞ (q b))
    (hpp : ∀ b s, p b s * p b s = p b s) (hqq : ∀ b s, q b s * q b s = q b s)
    (hP : ∀ b s v, p b s v = v ↔ v ∈ P b s)
    (hQ : ∀ b s v, q b s v = v ↔ v ∈ Q b s)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hpM : ∀ b s, ‖p b s‖ ≤ M) (hqM : ∀ b s, ‖q b s‖ ≤ M)
    (hpK : ∀ b s, ‖deriv (p b) s‖ ≤ K) (hqK : ∀ b s, ‖deriv (q b) s‖ ≤ K)
    (hClose : ∀ b s, ‖q b s - p b s‖ * (2*M+1) ≤ 1/2) :
    ∃ A : WeightedSourceGauge P Q,
      (∀ b s, A.forward.toFun (s, if b then 1 else 0) =
        q b s * p b s + (1 - q b s) * (1 - p b s)) ∧
      (∀ z, ‖A.forward.toFun z - 1‖ ≤ 1/2 ∧ ‖A.inverse.toFun z‖ ≤ 2) := by
  let C (b : Bool) (s : ℝ) := projectionCorrection (p b s) (q b s)
  have hSmooth (b : Bool) : ContDiff ℝ ∞ (C b) :=
    ((hq b).sub (hp b)).mul (((hp b).add (hp b)).sub contDiff_const)
  have hSmall (b : Bool) (s : ℝ) : ‖C b s‖ ≤ 1/2 :=
    (norm_projectionCorrection_le _ _ (hpM b s)).trans (hClose b s)
  obtain ⟨A,hEdge,hNear⟩ := exists_weightedSourceGauge P Q C hSmooth hSmall
    (show 0 ≤ K*(8*M+2) by positivity)
    (fun b s ↦ norm_deriv_projectionCorrection_le (p b) (q b)
      ((hp b).differentiable (by simp)) ((hq b).differentiable (by simp))
      hM hK (hpM b) (hqM b) (hpK b) (hqK b) s)
    (fun b s v ↦ projectionCorrection_maps_iff (P b s) (Q b s) (p b s) (q b s)
      (hpp b s) (hqq b s) (hP b s) (hQ b s) (hSmall b s) v)
  refine ⟨A,fun b s ↦ ?_,hNear⟩
  exact (hEdge b s).trans (projectionCorrection_transition _ _ (hpp b s))

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
