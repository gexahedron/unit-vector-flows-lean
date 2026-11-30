module

public import JainFirst.StripCompactnessMeanValue
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Interior area estimates for time-dependent strip coefficients

The existing Floer graph estimate and a compact-window taming constant give
ε-regularity for the full derivative and the actual area density. Together with
the boundary estimate, this supplies the two local analytic strip models.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Interior ε-regularity in a source-dependent tame coordinate chart. Both the
constant and the small-energy threshold are uniform on the displayed compact windows. -/
theorem exists_interior_area_meanValue_of_source_dependent
    {J : ℂ × V → V →L[ℝ] V} {σ : ℂ × V → V →L[ℝ] V →L[ℝ] ℝ}
    {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hσ : ContinuousOn σ (D ×ˢ K))
    (hpos : ∀ p ∈ D ×ˢ K, ∀ v ≠ 0, 0 < σ p v (J p v))
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃u : ℂ → V⦄ ⦃x : ℂ⦄ ⦃r R : ℝ⦄,
      0 < r → r < R → ContDiffOn ℝ 3 u (ball x R) →
      (∀ y ∈ ball x r, fderiv ℝ u y I = J (y, u y) (fderiv ℝ u y 1)) →
      (∀ y ∈ ball x r, y ∈ D ∧ u y ∈ K) →
      let Du := fderiv ℝ u
      let e y := σ (y, u y) (Du y 1) (J (y, u y) (Du y 1))
      IntegrableOn e (ball x r) → r ^ 2 + (∫ y in ball x r, e y) < δ →
        r ^ 2 * ‖Du x‖ ^ 2 ≤ B * (r ^ 2 + ∫ y in ball x r, e y) := by
  obtain ⟨δg, hδg, hmean⟩ :=
    TauCeti.Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_of_small_energy
      (X := 0) hW hJ contDiffOn_const hD hK hDKW hJsq
  have hJc := hJ.continuousOn.mono hDKW
  obtain ⟨c, hc, hcoerce⟩ := (hD.prod hK).exists_pos_forall_mul_norm_sq_le
    (b := fun p ↦ ((ContinuousLinearMap.compL ℝ V V ℝ).flip (J p)).comp (σ p))
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn hJc).clm_comp hσ)
    hpos
  obtain ⟨b₀, hb₀⟩ := (hD.prod hK).exists_bound_of_continuousOn hJc
  let b := 1 + |b₀|
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound (p : ℂ × V) (hp : p ∈ D ×ˢ K) : ‖J p‖ ≤ b :=
    (hb₀ p hp).trans (by dsimp [b]; linarith [le_abs_self b₀])
  let q := 1 + Real.pi + c⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨δg / q, div_pos hδg hq, (1 + b) ^ 2 * 8 * q / Real.pi,
    by positivity, ?_⟩
  intro u x r R hr hrR hu hcr huK Du e hint hE
  have hclosed : closedBall x r ⊆ ball x R := closedBall_subset_ball hrR
  have hDc : ContinuousOn Du (closedBall x r) :=
    (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hclosed
  have hD₁ := hDc.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hQi : IntegrableOn (fun y ↦ ‖Du y 1‖ ^ 2) (ball x r) :=
    (hD₁.norm.pow 2).integrableOn_compact (isCompact_closedBall x r)
      |>.mono_set ball_subset_closedBall
  let Q := ∫ y in ball x r, ‖Du y 1‖ ^ 2
  let E := ∫ y in ball x r, e y
  have hQ : 0 ≤ Q := setIntegral_nonneg measurableSet_ball (fun _ _ ↦ sq_nonneg _)
  have hQE : c * Q ≤ E := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQi.const_mul c) hint measurableSet_ball
      (fun y hy ↦ hcoerce (y, u y) (huK y hy) (Du y 1))
  have hEn : 0 ≤ E := (mul_nonneg hc.le hQ).trans hQE
  have hQE' : Q ≤ c⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa only [mul_comm] using hQE
  have hgraph : Real.pi * r ^ 2 + Q ≤ q * (r ^ 2 + E) := by
    calc
      _ ≤ Real.pi * r ^ 2 + c⁻¹ * E := add_le_add le_rfl hQE'
      _ ≤ q * (r ^ 2 + E) := by
        dsimp [q]
        nlinarith [sq_nonneg r, Real.pi_pos, inv_pos.2 hc]
  have hsmall : Real.pi * r ^ 2 + Q < δg :=
    hgraph.trans_lt (by simpa only [mul_comm, E] using (lt_div_iff₀ hq).1 hE)
  have hm := hmean hr.le (fun y hy ↦ (huK y hy).1)
    (hu.mono (ball_subset_ball hrR.le)) hD₁
    (fun y hy ↦ by simpa using hcr y hy) (fun y hy ↦ (huK y hy).2) hsmall
  have hop := (Du x).norm_le_of_apply_I_eq (hcr x (mem_ball_self hr))
    (hbound _ (huK x (mem_ball_self hr))) le_rfl
  have hdu : ‖Du x‖ ^ 2 ≤ (1 + b) ^ 2 * ‖Du x 1‖ ^ 2 := by
    calc
      _ ≤ ((1 + b) * ‖Du x 1‖) ^ 2 := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ Real.pi_pos).2
  calc
    r ^ 2 * ‖Du x‖ ^ 2 * Real.pi ≤
        (1 + b) ^ 2 * (Real.pi * r ^ 2 * ‖Du x 1‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hdu
        (mul_nonneg Real.pi_pos.le (sq_nonneg r))]
    _ ≤ (1 + b) ^ 2 * (8 * (q * (r ^ 2 + E))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hm' : Real.pi * r ^ 2 * ‖Du x 1‖ ^ 2 ≤ 8 * (Real.pi * r ^ 2 + Q) := by
        nlinarith [Real.pi_pos, sq_nonneg r]
      exact hm'.trans (mul_le_mul_of_nonneg_left hgraph (by norm_num))
    _ = (1 + b) ^ 2 * 8 * q * (r ^ 2 + E) := by ring

end JainFirst.StripCompactness
