module

public import JainFirst.StripCompactnessMeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Symplectic area estimates for source-dependent boundary charts

Uniform taming converts the graph estimate into an estimate for the actual area
density and the full derivative. The constants are uniform on compact source and
target coordinate windows. The boundary compatibility is imposed only on the real
source axis, and no genericity or regularity premise is used.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Boundary ε-regularity with the actual tame area density for a source-dependent
equation. The estimate controls the full derivative, including on the boundary.
Its source-area term is explicit and has no effect on concentration costs. -/
theorem exists_boundary_area_meanValue_of_source_dependent
    {J : ℂ × V → V →L[ℝ] V} {σ : ℂ × V → V →L[ℝ] V →L[ℝ] ℝ}
    {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hσ : ContinuousOn σ (D ×ˢ K))
    (hpos : ∀ p ∈ D ×ˢ K, ∀ v ≠ 0, 0 < σ p v (J p v))
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (hJL : ∀ p ∈ W, p.1.im = 0 → p.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫_ℝ = 0) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 < r → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y I =
          J (y, u y) (fderivWithin ℝ u boundaryHalfPlane y 1)) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ L) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r, y ∈ D ∧ u y ∈ K) →
      let Du := fderivWithin ℝ u boundaryHalfPlane
      let e y := σ (y, u y) (Du y 1) (J (y, u y) (Du y 1))
      let S := boundaryHalfPlane ∩ ball x r
      IntegrableOn e S → r ^ 2 + (∫ y in S, e y) < δ →
        ρ ^ 2 * ‖Du z‖ ^ 2 ≤ B * (r ^ 2 + ∫ y in S, e y) := by
  obtain ⟨δg, hδg, hmean⟩ :=
    exists_boundary_meanValue_of_source_dependent hW hJ hD hK hDKW hJsq hJL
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
  refine ⟨δg / q, div_pos hδg hq, (1 + b) ^ 2 * 16 * q / Real.pi,
    by positivity, ?_⟩
  intro u x z r R ρ hx hz hr hρ hrR hballs hu hcr huL huK Du e S hint hE
  have huniq : UniqueDiffOn ℝ (boundaryHalfPlane ∩ ball x R) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hclosed : boundaryHalfPlane ∩ closedBall x r ⊆ boundaryHalfPlane ∩ ball x R :=
    inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hScl : IsCompact (boundaryHalfPlane ∩ closedBall x r) :=
    (isCompact_closedBall x r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall)
      inter_subset_right
  have hSc : S ⊆ boundaryHalfPlane ∩ closedBall x r :=
    inter_subset_inter_right _ ball_subset_closedBall
  have hDc : ContinuousOn Du (boundaryHalfPlane ∩ closedBall x r) :=
    ((hu.continuousOn_fderivWithin huniq (by norm_num)).mono hclosed).congr
      fun y hy ↦ (fderivWithin_inter (isOpen_ball.mem_nhds (hclosed hy).2)).symm
  have hQi : IntegrableOn (fun y ↦ ‖Du y 1‖ ^ 2) S :=
    ((hDc.clm_apply (continuousOn_const (c := (1 : ℂ)))).norm.pow 2)
      |>.integrableOn_compact hScl |>.mono_set hSc
  have hSi : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) S :=
    continuousOn_const.integrableOn_compact hScl |>.mono_set hSc
  have hSm : MeasurableSet S :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
  let Q := ∫ y in S, ‖Du y 1‖ ^ 2
  let E := ∫ y in S, e y
  have hQ : 0 ≤ Q := setIntegral_nonneg hSm (fun _ _ ↦ sq_nonneg _)
  have hQE : c * Q ≤ E := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQi.const_mul c) hint hSm
      (fun y hy ↦ hcoerce (y, u y) (huK y hy) (Du y 1))
  have hEn : 0 ≤ E := (mul_nonneg hc.le hQ).trans hQE
  have hQE' : Q ≤ c⁻¹ * E := by
    rw [inv_mul_eq_div, le_div_iff₀ hc]
    simpa only [mul_comm] using hQE
  have harea : volume.real S ≤ Real.pi * r ^ 2 := by
    exact (measureReal_mono (show S ⊆ ball x r from inter_subset_right)).trans_eq
      (Complex.volume_real_ball x hr.le)
  have hgraph : (∫ y in S, (1 + ‖Du y 1‖ ^ 2)) ≤ q * (r ^ 2 + E) := by
    rw [integral_add hSi hQi]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    change volume.real S + Q ≤ q * (r ^ 2 + E)
    calc
      _ ≤ Real.pi * r ^ 2 + c⁻¹ * E := add_le_add harea hQE'
      _ ≤ q * (r ^ 2 + E) := by
        dsimp [q]
        nlinarith [sq_nonneg r, Real.pi_pos, inv_pos.2 hc]
  have hsmall : (∫ y in S, (1 + ‖Du y 1‖ ^ 2)) < δg :=
    hgraph.trans_lt (by simpa only [mul_comm, E] using (lt_div_iff₀ hq).1 hE)
  have hm := hmean hx hz hρ.le hrR hballs hu hcr huL huK hsmall
  have hzS : z ∈ S := ⟨hz, hballs (mem_ball_self hρ)⟩
  have hop := (Du z).norm_le_of_apply_I_eq (hcr z hzS) (hbound _ (huK z hzS)) le_rfl
  have hdu : ‖Du z‖ ^ 2 ≤ (1 + b) ^ 2 * (1 + ‖Du z 1‖ ^ 2) := by
    calc
      _ ≤ ((1 + b) * ‖Du z 1‖) ^ 2 := by gcongr
      _ = (1 + b) ^ 2 * ‖Du z 1‖ ^ 2 := by ring
      _ ≤ _ := by nlinarith [sq_nonneg (1 + b)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ Real.pi_pos).2
  calc
    ρ ^ 2 * ‖Du z‖ ^ 2 * Real.pi ≤
        (1 + b) ^ 2 * (Real.pi * ρ ^ 2 * (1 + ‖Du z 1‖ ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hdu
        (mul_nonneg Real.pi_pos.le (sq_nonneg ρ))]
    _ ≤ (1 + b) ^ 2 * (16 * (q * (r ^ 2 + E))) := by
      exact mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left hgraph (by norm_num))) (sq_nonneg _)
    _ = (1 + b) ^ 2 * 16 * q * (r ^ 2 + E) := by ring

end JainFirst.StripCompactness
