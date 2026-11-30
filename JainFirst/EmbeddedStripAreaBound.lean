module

public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import all JainFirst.StripBubble3ManifoldJets
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A compact target form bound in the actual ambient derivative

A local smooth retraction of an embedding pulls the genuine target form back
to an ambient chart. Its operator norm is bounded on a compact ball. Finitely
many such balls control the form everywhere on the compact target.
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The evaluations of the actual smooth two-form are bounded by the product
of the actual embedded tangent norms, uniformly on the compact target. -/
theorem exists_abs_eval₂_le_ambient_tangent_product
    (form : SmoothTwoForm I M) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) :
    ∃ C > 0, ∀ (x : M) (v w : TangentSpace I x),
      |form.eval₂ x v w| ≤ C * (‖mvfderiv I e x v‖ * ‖mvfderiv I e x w‖) := by
  classical
  have hlocal (x : M) : ∃ r > 0, ∃ C > 0, ∀ y : M, e y ∈ ball (e x) r →
      ∀ v w : TangentSpace I y,
        |form.eval₂ y v w| ≤ C * (‖mvfderiv I e y v‖ * ‖mvfderiv I e y w‖) := by
    obtain ⟨U, hU, hx, re, hre, hid⟩ := (he'.isImmersionAt x).exists_contMDiffOn_retraction he
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU (e x) hx
    let α : W → W [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, W) I re form.val
    have hα : ContinuousOn α U := (form.contDiffOn_mpullback hU hre).continuousOn
    have hrU' : closedBall (e x) (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrU
    obtain ⟨C, hC⟩ := (isCompact_closedBall (e x) (r / 2)).exists_bound_of_continuousOn
      (hα.mono hrU')
    let B := max 1 C
    refine ⟨r / 2, half_pos hr, B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro y hy v w
    have hye : e y ∈ U := hrU' (ball_subset_closedBall hy)
    have heq : re ∘ e =ᶠ[𝓝 y] id := by
      filter_upwards [(hU.preimage he.continuous).mem_nhds hye] with p hp
      exact hid p hp
    have hd : MDifferentiableAt 𝓘(ℝ, W) I re (e y) :=
      (hre.contMDiffAt (hU.mem_nhds hye)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt I 𝓘(ℝ, W) e y := he'.contMDiff.mdifferentiable (by simp) y
    have hform : mpullback I 𝓘(ℝ, W) e α y = form.val y := by
      rw [show α = mpullback 𝓘(ℝ, W) I re form.val from rfl,
        ← mpullback_comp_at hde hd, heq.mpullback_eq, mpullback_id]
    have hEval : form.eval₂ y v w = α (e y) ![mvfderiv I e y v, mvfderiv I e y w] := by
      rw [SmoothBundleForm.eval₂_apply, ← hform, mpullback_apply_pair]
      rfl
    rw [hEval, ← Real.norm_eq_abs]
    have hnorm := (α (e y)).le_opNorm ![mvfderiv I e y v, mvfderiv I e y w]
    rw [Fin.prod_univ_two] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right
      ((hC _ (ball_subset_closedBall hy)).trans (le_max_right _ _)) (by positivity))
  choose r hr C hC hloc using hlocal
  let U (x : M) := e ⁻¹' ball (e x) (r x)
  have hU (x : M) : IsOpen (U x) := isOpen_ball.preimage he.continuous
  have hcover : (univ : Set M) ⊆ ⋃ x, U x := fun x _ ↦
    mem_iUnion.2 ⟨x, mem_ball_self (hr x)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let B := 1 + ∑ x ∈ F, C x
  have hB : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ ↦ (hC x).le)
  refine ⟨B, hB, fun x v w ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF (mem_univ x))
  have hCB : C y ≤ B := by
    have h := Finset.single_le_sum (f := C) (fun z _ ↦ (hC z).le) hy
    dsimp [B]
    linarith
  exact (hloc y x hxy v w).trans (mul_le_mul_of_nonneg_right hCB (by positivity))

end JainFirst.StripCompactness
