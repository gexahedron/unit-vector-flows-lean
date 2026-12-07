module

public import JainFirst.Analysis.FredholmValueEstimate
public import Mathlib.Topology.MetricSpace.Isometry

/-! Continuity of the inverse on native relative zeros. The compact-open value
and Hilbert parameter suffice locally if the literal state derivative has
closed range and finite kernel. Neither its surjectivity nor parameter
regularity is asserted. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {X Y Z P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Difference estimate for two exact zeros of one joint operator with
coefficients continuous in the observed value and the relative parameter. -/
theorem norm_sub_le_of_relative_value_zero
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z) (B : Z × P → X →L[ℝ] Y) (F : Z × P → Y)
    {C : ℝ} (hC : 0 < C) (hEst : ∀ x : X, ‖x‖ ≤ C * (‖L x‖ + ‖V x‖))
    {x y : X × P}
    (hx : B (V x.1,x.2) x.1 + F (V x.1,x.2) = 0)
    (hy : B (V y.1,y.2) y.1 + F (V y.1,y.2) = 0)
    (hsmall : C * ‖L - B (V x.1,x.2)‖ ≤ 1 / 2) :
    ‖x.1 - y.1‖ ≤ (2 * C) * (‖V x.1 - V y.1‖ +
      ‖B (V x.1,x.2) - B (V y.1,y.2)‖ * ‖y.1‖ + ‖F (V x.1,x.2) - F (V y.1,y.2)‖) := by
  let a := (V x.1,x.2)
  let b := (V y.1,y.2)
  change B a x.1 + F a = 0 at hx
  change B b y.1 + F b = 0 at hy
  have hsplit : L (x.1 - y.1) =
      (L - B a) (x.1 - y.1) + (B b - B a) y.1 + (F b - F a) := by
    simp only [sub_apply, map_sub, eq_neg_of_add_eq_zero_right hx,
      eq_neg_of_add_eq_zero_right hy]
    abel
  have hB : ‖(B b - B a) y.1‖ ≤ ‖B a - B b‖ * ‖y.1‖ := by
    rw [norm_sub_rev (B a) (B b)]
    exact (B b - B a).le_opNorm y.1
  have hL : ‖L (x.1 - y.1)‖ ≤ ‖L - B a‖ * ‖x.1 - y.1‖ +
      ‖B a - B b‖ * ‖y.1‖ + ‖F a - F b‖ := by
    rw [hsplit, norm_sub_rev (F a) (F b)]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((L - B a).le_opNorm _) hB)) le_rfl)
  have he := hEst (x.1 - y.1)
  rw [V.map_sub] at he
  have hAbs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x.1 - y.1))
  have h :=
    calc
      ‖x.1 - y.1‖ ≤ C * (‖L (x.1 - y.1)‖ + ‖V x.1 - V y.1‖) := he
      _ ≤ C * (‖L - B a‖ * ‖x.1 - y.1‖ +
          ‖B a - B b‖ * ‖y.1‖ + ‖F a - F b‖ + ‖V x.1 - V y.1‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) hC.le
      _ = (C * ‖L - B a‖) * ‖x.1 - y.1‖ + C * (‖V x.1 - V y.1‖ +
          ‖B a - B b‖ * ‖y.1‖ + ‖F a - F b‖) := by ring
      _ ≤ (1/2) * ‖x.1 - y.1‖ + C * (‖V x.1 - V y.1‖ +
          ‖B a - B b‖ * ‖y.1‖ + ‖F a - F b‖) := add_le_add hAbs le_rfl
  change ‖x.1 - y.1‖ ≤ (2 * C) * (‖V x.1 - V y.1‖ +
    ‖B a - B b‖ * ‖y.1‖ + ‖F a - F b‖)
  linarith only [h]

omit [NormedSpace ℝ P] in
/-- The parameter-preserving value map is a topological embedding on all
local zeros with nearby observed values, without imposing a state-norm
bound. The closed-range estimate is explicitly for the fixed-state operator. -/
theorem exists_isEmbedding_value_parameter_on_relative_zeros [CompleteSpace X] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (V : X →L[ℝ] Z)
    (hclosed : IsClosed (L.range : Set Y)) (hfinite : FiniteDimensional ℝ L.ker)
    (hV : InjOn V (L.ker : Set X))
    (B : Z × P → X →L[ℝ] Y) (F : Z × P → Y)
    {a₀ : P} (U : Set (Z × P)) (hU : IsOpen U) (h0 : (0,a₀) ∈ U)
    (hB : ContinuousOn B U) (hF : ContinuousOn F U) (hBL : B (0,a₀) = L) :
    ∃ r > (0 : ℝ), ball (0,a₀) r ⊆ U ∧
      IsEmbedding (fun x : {x : X × P // (V x.1,x.2) ∈ ball (0,a₀) r ∧
        B (V x.1,x.2) x.1 + F (V x.1,x.2) = 0} ↦ (V x.val.1,x.val.2)) := by
  obtain ⟨C, hC, hEst⟩ :=
    JainFirst.Analysis.exists_norm_le_mul_add_of_closedRange_finiteKer L V hclosed hfinite hV
  let small : Set (Z × P) := (fun z ↦ C * ‖L - B z‖) ⁻¹' Iio (1 / 2)
  have hBA := (hB (0,a₀) h0).continuousAt (hU.mem_nhds h0)
  have hsmall : small ∈ 𝓝 (0,a₀) := by
    have hCA : ContinuousAt (fun z ↦ C * ‖L - B z‖) (0,a₀) :=
      continuousAt_const.mul ((continuousAt_const.sub hBA).norm)
    have hlt : Iio (1 / 2 : ℝ) ∈ 𝓝 (C * ‖L - B (0,a₀)‖) := by
      rw [hBL, sub_self, norm_zero, mul_zero]
      exact gt_mem_nhds (by norm_num)
    exact hCA.preimage_mem_nhds hlt
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds h0) hsmall)
  let State := {x : X × P // (V x.1,x.2) ∈ ball (0,a₀) r ∧
    B (V x.1,x.2) x.1 + F (V x.1,x.2) = 0}
  let read (x : State) : Z × P := (V x.val.1,x.val.2)
  have hRead : Continuous read :=
    (V.continuous.comp continuous_fst |>.prodMk continuous_snd).comp continuous_subtype_val
  have hU' (x : State) : read x ∈ U := (hrsub x.property.1).1
  have hdiff (x y : State) :
      ‖x.val.1 - y.val.1‖ ≤ (2 * C) *
        (‖(read x).1 - (read y).1‖ + ‖B (read x) - B (read y)‖ * ‖y.val.1‖ +
          ‖F (read x) - F (read y)‖) :=
    norm_sub_le_of_relative_value_zero L V B F hC hEst x.property.2 y.property.2
      (show C * ‖L - B (read x)‖ < 1 / 2 from (hrsub x.property.1).2).le
  refine ⟨r, hr, fun z hz ↦ (hrsub hz).1, ⟨isInducing_iff_nhds.2 ?_, ?_⟩⟩
  · intro y
    let l := comap read (𝓝 (read y))
    change 𝓝 y = l
    refine le_antisymm (hRead.tendsto y).le_comap ?_
    have hv : Tendsto read l (𝓝 (read y)) := tendsto_comap
    have hv₁ := continuousAt_fst.tendsto.comp hv
    have hv₂ := continuousAt_snd.tendsto.comp hv
    have hb := ((hB (read y) (hU' y)).continuousAt (hU.mem_nhds (hU' y))).tendsto.comp hv
    have hf := ((hF (read y) (hU' y)).continuousAt (hU.mem_nhds (hU' y))).tendsto.comp hv
    have hn₁ := tendsto_iff_norm_sub_tendsto_zero.1 hv₁
    have hnb := tendsto_iff_norm_sub_tendsto_zero.1 hb
    have hnf := tendsto_iff_norm_sub_tendsto_zero.1 hf
    have hlim : Tendsto (fun x : State ↦ (2 * C) *
        (‖(read x).1 - (read y).1‖ + ‖B (read x) - B (read y)‖ * ‖y.val.1‖ +
          ‖F (read x) - F (read y)‖)) l (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, add_zero, mul_zero] using
        ((hn₁.add (hnb.mul_const ‖y.val.1‖)).add hnf).const_mul (2 * C)
    have hd : Tendsto (fun x : State ↦ ‖x.val.1 - y.val.1‖) l (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x ↦ hdiff x y) hlim
    have hvals₁ : Tendsto (fun x : State ↦ x.val.1) l (𝓝 y.val.1) :=
      tendsto_iff_norm_sub_tendsto_zero.2 hd
    have hvals : Tendsto (Subtype.val : State → X × P) l (𝓝 y.val) := hvals₁.prodMk_nhds hv₂
    have hn : 𝓝 y = comap (Subtype.val : State → X × P) (𝓝 y.val) :=
      nhds_subtype_eq_comap (x := y.val) (h := y.property)
    rw [hn]
    exact hvals.le_comap
  · intro x y heq
    have heq' : read x = read y := heq
    apply Subtype.ext
    apply Prod.ext
    · apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      simpa only [heq', sub_self, norm_zero, zero_mul, add_zero, mul_zero] using hdiff x y
    · exact congrArg (Prod.snd : Z × P → P) heq'

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
