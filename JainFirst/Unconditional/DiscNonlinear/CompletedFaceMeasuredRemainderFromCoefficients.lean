module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalMeasuredJets
public import JainFirst.StripGluingNewton
import all JainFirst.StripGluingQuasilinear

/-! The measured quadratic estimate uses precisely the three measured
slots: in particular, the lower-order factor multiplies the same
measured value and no norm comparison to flat jets is used. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction ENNReal

namespace JainFirst.Unconditional.DiscNonlinear

open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {α X E : Type} [TopologicalSpace α] [MeasurableSpace α]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α}

/-- An a.e. factored section and centre derivative, with the two actual
fibre Lipschitz constants, give the uniform measured remainder on
fibre-ball states, without a source-norm smallness premise. -/
theorem norm_measured_remainder_sub_le_of_actual_jets
    (J : X →ₗᵢ[ℝ] Lp (E × E × E) 4 μ) (R : X →L[ℝ] (α →ᵇ E))
    (F : X → Lp E 4 μ) (D : X →L[ℝ] Lp E 4 μ)
    (g h : α → E → E →L[ℝ] E) (B : Set α) (hB : ∀ᵐ z ∂μ, z ∈ B)
    {r K : ℝ} (hK : 0 ≤ K) (region : Set X)
    (hLip : ∀ z ∈ B, ∀ u ∈ ball (0 : E) r, ∀ v ∈ ball (0 : E) r,
      ‖g z u - g z v‖ ≤ K * ‖u-v‖ ∧ ‖h z u - h z v‖ ≤ K * ‖u-v‖)
    (hEq : ∀ x ∈ region, (F x : α → E) =ᵐ[μ] fun z ↦
      F 0 z + (J x z).2.1 + g z (R x z) (J x z).2.2 + h z (R x z) (J x z).1)
    (hD : ∀ x : X, (D x : α → E) =ᵐ[μ] fun z ↦
      (J x z).2.1 + g z 0 (J x z).2.2 + h z 0 (J x z).1)
    (x y : X) (hx : x ∈ region) (hy : y ∈ region)
    (hSmallX : ∀ z ∈ B, R x z ∈ ball (0 : E) r)
    (hSmallY : ∀ z ∈ B, R y z ∈ ball (0 : E) r) :
    ‖remainder F D x - remainder F D y‖ ≤
      2 * K * ((‖R x‖ + ‖R y‖) * ‖x-y‖ + ‖R (x-y)‖ * (‖x‖ + ‖y‖)) := by
  let A := F x - F y - D (x-y)
  have hA : remainder F D x - remainder F D y = A := by
    unfold remainder A
    rw [map_sub]
    abel
  rw [hA]
  have hV (b : X) (z : α) : ‖R b z‖ ≤ ‖R b‖ := (R b).norm_coe_le_norm z
  have hVD (z : α) : ‖R x z - R y z‖ ≤ ‖R (x-y)‖ := by
    have hb := hV (x-y) z
    rw [map_sub,sub_apply] at hb
    rw [map_sub]
    exact hb
  have hJ : (J (x-y) : α → E × E × E) =ᵐ[μ] fun z ↦ J x z - J y z := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J x) (J y)] with z hz
    simpa only [Pi.sub_apply] using hz
  have hAE : ∀ᵐ z ∂μ, ‖A z‖ ≤
      (2*K*‖R x‖) * ‖J (x-y) z‖ + (2*K*‖R (x-y)‖) * ‖J y z‖ + 0 * ‖J y z‖ := by
    filter_upwards [Lp.coeFn_sub (F x - F y) (D (x-y)), Lp.coeFn_sub (F x) (F y),
      hEq x hx, hEq y hy, hD (x-y), hJ, hB] with z ha hxy hX hY hd hj hz
    let u := R x z
    let v := R y z
    let j := J (x-y) z
    let q := J y z
    have hu : u ∈ ball (0 : E) r := hSmallX z hz
    have hv : v ∈ ball (0 : E) r := hSmallY z hz
    have h0 : (0 : E) ∈ ball (0 : E) r :=
      mem_ball_self ((norm_nonneg u).trans_lt (mem_ball_zero_iff.mp hu))
    have hRead : A z = (g z u - g z 0) j.2.2 + (h z u - h z 0) j.1 +
        ((g z u - g z v) q.2.2 + (h z u - h z v) q.1) := by
      change ((F x - F y) - D (x-y)) z = _
      rw [ha,Pi.sub_apply,hxy,Pi.sub_apply,hX,hY,hd]
      change _ - _ - (j.2.1 + g z 0 j.2.2 + h z 0 j.1) = _
      have hj' : j = J x z - J y z := hj
      rw [hj']
      simp only [sub_apply,map_sub,Prod.fst_sub,Prod.snd_sub]
      abel
    have htr (l : E →L[ℝ] E) (hl : ‖l‖ ≤ K*‖R x‖) (w : E) (hw : ‖w‖ ≤ ‖j‖) :
        ‖l w‖ ≤ (K*‖R x‖) * ‖j‖ :=
      (l.le_opNorm w).trans (mul_le_mul hl hw (norm_nonneg _) (by positivity))
    have htr' (l : E →L[ℝ] E) (hl : ‖l‖ ≤ K*‖R (x-y)‖) (w : E) (hw : ‖w‖ ≤ ‖q‖) :
        ‖l w‖ ≤ (K*‖R (x-y)‖) * ‖q‖ :=
      (l.le_opNorm w).trans (mul_le_mul hl hw (norm_nonneg _) (by positivity))
    have hB₀ := hLip z hz u hu 0 h0
    have hB₁ := hLip z hz u hu v hv
    have hK₀ : K*‖u-0‖ ≤ K*‖R x‖ := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (hV x z) hK
    have hK₁ : K*‖u-v‖ ≤ K*‖R (x-y)‖ :=
      mul_le_mul_of_nonneg_left (hVD z) hK
    rw [hRead]
    apply (norm_add_le _ _).trans
    have h₀ := (norm_add_le _ _).trans (add_le_add
      (htr _ (hB₀.1.trans hK₀) j.2.2 ((norm_snd_le j.2).trans (norm_snd_le j)))
      (htr _ (hB₀.2.trans hK₀) j.1 (norm_fst_le j)))
    have h₁ := (norm_add_le _ _).trans (add_le_add
      (htr' _ (hB₁.1.trans hK₁) q.2.2 ((norm_snd_le q.2).trans (norm_snd_le q)))
      (htr' _ (hB₁.2.trans hK₁) q.1 (norm_fst_le q)))
    exact (add_le_add h₀ h₁).trans_eq (by ring)
  have h := norm_le_three_of_ae_norm_le (f := A) (g := J (x-y)) (h := J y) (k := J y)
    (a := 2*K*‖R x‖) (b := 2*K*‖R (x-y)‖) (c := 0) (by positivity) (by positivity) le_rfl hAE
  simp only [J.norm_map] at h
  refine h.trans ?_
  calc
    _ = 2*K*(‖R x‖*‖x-y‖ + ‖R (x-y)‖*‖y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg (R y))) (norm_nonneg (x-y)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x)) (norm_nonneg (R (x-y)))))
      (mul_nonneg (by norm_num) hK)

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.norm_measured_remainder_sub_le_of_actual_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.norm_measured_remainder_sub_le_of_actual_jets
