module

public import TauCeti.Analysis.Normed.Operator.ClosedRange
public import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Closed-range estimates with a value reader

The readout controls the finite-dimensional kernel, and the closed-range
estimate controls a complementary direction. On small nonlinear zeros the
readout therefore induces the original topology.
-/

public noncomputable section

open Filter Function Metric Set Submodule Topology
open scoped Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- An injective readout of the finite-dimensional kernel removes the
kernel term from the a priori estimate of a closed-range operator. -/
theorem exists_norm_le_mul_add_of_closedRange_finiteKer [CompleteSpace X] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z) (hclosed : IsClosed (L.range : Set Y))
    (hfinite : FiniteDimensional ℝ L.ker) (hV : InjOn V (L.ker : Set X)) :
    ∃ C > (0 : ℝ), ∀ x : X, ‖x‖ ≤ C * (‖L x‖ + ‖V x‖) := by
  let : FiniteDimensional ℝ L.ker := hfinite
  obtain ⟨Q, hQ⟩ := (Submodule.ClosedComplemented.of_finiteDimensional L.ker).exists_isTopCompl
  obtain ⟨a, ha, haQ⟩ := L.exists_norm_le_mul_norm_of_mem hclosed hQ
  let Vker : L.ker →L[ℝ] Z := V.comp L.ker.subtypeL
  have hVker : Injective Vker := by
    intro k l h
    exact Subtype.ext (hV k.property l.property h)
  obtain ⟨W, hW⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hVker
  let A := (1 + ‖W‖ * ‖V‖) * a
  let C := max A ‖W‖
  have hA : 0 < A := mul_pos (by positivity) ha
  refine ⟨C, hA.trans_le (le_max_left _ _), fun x ↦ ?_⟩
  let p : L.ker := L.ker.projectionOntoL Q hQ x
  let q : X := Q.projectionL L.ker hQ.symm x
  have hpq : (p : X) + q = x := Submodule.projectionL_add_projectionL_eq_self hQ x
  have hq : ‖q‖ ≤ a * ‖L x‖ := by
    have h := haQ q (Submodule.projectionL_apply_mem hQ.symm x)
    rw [show L q = L x from L.apply_projectionL_ker hQ.symm x] at h
    exact h
  have hp : ‖(p : X)‖ ≤ ‖W‖ * ‖V (p : X)‖ := by
    have h := W.le_opNorm (Vker p)
    rw [hW p] at h
    exact h
  have hpV : ‖V (p : X)‖ ≤ ‖V x‖ + ‖V‖ * ‖q‖ := by
    have h : V (p : X) + V q = V x := by
      simpa only [map_add] using congrArg (fun y : X ↦ V y) hpq
    rw [eq_sub_of_add_eq h]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (V.le_opNorm q))
  calc
    ‖x‖ = ‖(p : X) + q‖ := congrArg norm hpq.symm
    _ ≤ ‖(p : X)‖ + ‖q‖ := norm_add_le _ _
    _ ≤ ‖W‖ * (‖V x‖ + ‖V‖ * ‖q‖) + ‖q‖ :=
      add_le_add (hp.trans (mul_le_mul_of_nonneg_left hpV (norm_nonneg W))) le_rfl
    _ = (1 + ‖W‖ * ‖V‖) * ‖q‖ + ‖W‖ * ‖V x‖ := by ring
    _ ≤ A * ‖L x‖ + ‖W‖ * ‖V x‖ := by
      rw [show A * ‖L x‖ = (1 + ‖W‖ * ‖V‖) * (a * ‖L x‖) from mul_assoc _ _ _]
      have hcoef : 0 ≤ 1 + ‖W‖ * ‖V‖ := by positivity
      exact add_le_add (mul_le_mul_of_nonneg_left hq hcoef) le_rfl
    _ ≤ C * ‖L x‖ + C * ‖V x‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (‖L x‖ + ‖V x‖) := (mul_add _ _ _).symm

/-- The difference of two zeros can be controlled by their readouts and
the variation of the operator family at those readouts. -/
theorem norm_sub_le_of_value_dependent_zeros (L : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (B : Z → X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (hEst : ∀ x : X, ‖x‖ ≤ C * (‖L x‖ + ‖V x‖))
    {x y : X} (hx : B (V x) x = 0) (hy : B (V y) y = 0)
    (hsmall : C * ‖L - B (V x)‖ ≤ 1 / 2) :
    ‖x - y‖ ≤ (2 * C) * (‖V x - V y‖ + ‖B (V x) - B (V y)‖ * ‖y‖) := by
  have hsplit : L (x - y) =
      (L - B (V x)) (x - y) + (B (V y) - B (V x)) y := by
    simp only [sub_apply, map_sub, hx, hy]
    abel
  have hB : ‖(B (V y) - B (V x)) y‖ ≤ ‖B (V x) - B (V y)‖ * ‖y‖ := by
    rw [norm_sub_rev (B (V x)) (B (V y))]
    exact (B (V y) - B (V x)).le_opNorm y
  have hL : ‖L (x - y)‖ ≤ ‖L - B (V x)‖ * ‖x - y‖ + ‖B (V x) - B (V y)‖ * ‖y‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((L - B (V x)).le_opNorm (x - y)) hB)
  have hEst' := hEst (x - y)
  rw [map_sub V] at hEst'
  have hAbs : C * ‖L - B (V x)‖ * ‖x - y‖ ≤ (1 / 2) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have h := calc
    ‖x - y‖ ≤ C * (‖L (x - y)‖ + ‖V x - V y‖) := hEst'
    _ ≤ C * (‖L - B (V x)‖ * ‖x - y‖ + ‖B (V x) - B (V y)‖ * ‖y‖ + ‖V x - V y‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hC.le
    _ = (C * ‖L - B (V x)‖) * ‖x - y‖ + C * (‖V x - V y‖ + ‖B (V x) - B (V y)‖ * ‖y‖) := by ring
    _ ≤ (1 / 2) * ‖x - y‖ + C * (‖V x - V y‖ + ‖B (V x) - B (V y)‖ * ‖y‖) :=
      add_le_add hAbs le_rfl
  linarith only [h]

/-- Near a closed-range finite-kernel linearization, the readout is a
topological embedding on the zeros of an operator family depending
continuously on that readout. -/
theorem exists_isEmbedding_value_on_small_zeroSet [CompleteSpace X] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z) (hclosed : IsClosed (L.range : Set Y))
    (hfinite : FiniteDimensional ℝ L.ker) (hV : InjOn V (L.ker : Set X))
    (B : Z → X →L[ℝ] Y) (U : Set Z) (hU : IsOpen U) (h0 : (0 : Z) ∈ U)
    (hB : ContinuousOn B U) (hBL : B 0 = L) :
    ∃ r > (0 : ℝ), ball (0 : Z) r ⊆ U ∧
      IsEmbedding (fun x : {x : X // V x ∈ ball (0 : Z) r ∧ B (V x) x = 0} ↦ V x.val) := by
  obtain ⟨C, hC, hEst⟩ := exists_norm_le_mul_add_of_closedRange_finiteKer L V hclosed hfinite hV
  let small : Set Z := (fun z ↦ C * ‖L - B z‖) ⁻¹' Iio (1 / 2)
  have hBA : ContinuousAt B (0 : Z) := (hB 0 h0).continuousAt (hU.mem_nhds h0)
  have hsmall : small ∈ 𝓝 (0 : Z) := by
    have hCA : ContinuousAt (fun z ↦ C * ‖L - B z‖) (0 : Z) :=
      continuousAt_const.mul ((continuousAt_const.sub hBA).norm)
    have hlt : Iio (1 / 2 : ℝ) ∈ 𝓝 (C * ‖L - B 0‖) := by
      rw [hBL, sub_self, norm_zero, mul_zero]
      exact gt_mem_nhds (by norm_num)
    exact hCA.preimage_mem_nhds hlt
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds h0) hsmall)
  let State := {x : X // V x ∈ ball (0 : Z) r ∧ B (V x) x = 0}
  let read (x : State) := V x.val
  have hU' (x : State) : read x ∈ U := (hrsub x.property.1).1
  have hdiff (x y : State) :
      ‖x.val - y.val‖ ≤ (2 * C) * (‖read x - read y‖ + ‖B (read x) - B (read y)‖ * ‖y.val‖) :=
    norm_sub_le_of_value_dependent_zeros L V B hC hEst x.property.2 y.property.2
      (show C * ‖L - B (read x)‖ < 1 / 2 from (hrsub x.property.1).2).le
  have hread : Continuous read := V.continuous.comp continuous_subtype_val
  refine ⟨r, hr, fun z hz ↦ (hrsub hz).1, ?_⟩
  refine ⟨isInducing_iff_nhds.2 ?_, ?_⟩
  · intro y
    let l := comap read (𝓝 (read y))
    change 𝓝 y = l
    refine le_antisymm (hread.tendsto y).le_comap ?_
    have hv : Tendsto read l (𝓝 (read y)) := tendsto_comap
    have hb : Tendsto (fun x : State ↦ B (read x)) l (𝓝 (B (read y))) :=
      ((hB (read y) (hU' y)).continuousAt (hU.mem_nhds (hU' y))).tendsto.comp hv
    have hvn := tendsto_iff_norm_sub_tendsto_zero.1 hv
    have hbn := tendsto_iff_norm_sub_tendsto_zero.1 hb
    have hlim : Tendsto (fun x : State ↦ (2 * C) *
        (‖read x - read y‖ + ‖B (read x) - B (read y)‖ * ‖y.val‖)) l (𝓝 0) := by
      simpa only [zero_mul, add_zero, mul_zero] using
        (hvn.add (hbn.mul_const ‖y.val‖)).const_mul (2 * C)
    have hd : Tendsto (fun x : State ↦ ‖x.val - y.val‖) l (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x ↦ hdiff x y) hlim
    have hvals : Tendsto (Subtype.val : State → X) l (𝓝 y.val) :=
      tendsto_iff_norm_sub_tendsto_zero.2 hd
    have hn : 𝓝 y = comap (Subtype.val : State → X) (𝓝 y.val) :=
      nhds_subtype_eq_comap (x := y.val) (h := y.property)
    rw [hn]
    exact hvals.le_comap
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have h' : read x = read y := h
    simpa only [h', sub_self, norm_zero, zero_mul, add_zero, mul_zero] using hdiff x y

end JainFirst.Analysis
