module

public import JainFirst.EmbeddedStripAreaBound
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import all TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # A uniform chart derivative bound through the actual ambient embedding -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a compact set contained in the actual chart source, its differential
is bounded by the embedded tangent norm with one common constant. -/
theorem exists_norm_mvfderiv_chart_le_ambient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {K : Set M} (hK : IsCompact K) (hKψ : K ⊆ ψ.source) :
    ∃ B > 0, ∀ y ∈ K, ∀ v : TangentSpace I y,
      ‖mvfderiv I ψ y v‖ ≤ B * ‖mvfderiv I e y v‖ := by
  classical
  have hlocal (x : K) : ∃ r > 0, ∃ B > 0, ∀ y : M, e y ∈ ball (e x) r →
      ∀ v : TangentSpace I y, ‖mvfderiv I ψ y v‖ ≤ B * ‖mvfderiv I e y v‖ := by
    obtain ⟨U, hU, hx, re, hre, hid⟩ := (he'.isImmersionAt (x : M)).exists_contMDiffOn_retraction he
    let O := U ∩ re ⁻¹' ψ.source
    have hO : IsOpen O := hre.continuousOn.isOpen_inter_preimage hU ψ.open_source
    have hxO : e x ∈ O := ⟨hx, by change re (e x) ∈ ψ.source; rw [hid x hx]; exact hKψ x.property⟩
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO (e x) hxO
    let f : W → V := ψ ∘ re
    have hf : ContDiffOn ℝ ∞ f O :=
      (ψ.contMDiffOn.comp (hre.mono inter_subset_left) (fun _ hy ↦ hy.2)).contDiffOn
    have hfD : ContinuousOn (fderiv ℝ f) O := by
      apply (hf.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).congr
      intro y hy
      exact (fderivWithin_of_mem_nhds (hO.mem_nhds hy)).symm
    have hrO' : closedBall (e x) (r / 2) ⊆ O :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrO
    obtain ⟨B, hB⟩ := (isCompact_closedBall (e x) (r / 2)).exists_bound_of_continuousOn (hfD.mono hrO')
    refine ⟨r / 2, half_pos hr, max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro y hy v
    have hyo : e y ∈ O := hrO' (ball_subset_closedBall hy)
    have heq : f ∘ e =ᶠ[𝓝 y] (ψ : M → V) := by
      filter_upwards [(hO.preimage he.continuous).mem_nhds hyo] with p hp
      change ψ (re (e p)) = ψ p
      rw [hid p hp.1]
    have hf' : MDifferentiableAt 𝓘(ℝ, W) 𝓘(ℝ, V) f (e y) :=
      ((hf.contDiffAt (hO.mem_nhds hyo)).contMDiffAt).mdifferentiableAt (by simp)
    have he'₁ : MDifferentiableAt I 𝓘(ℝ, W) e y := he'.contMDiff.mdifferentiable (by simp) y
    have hread : mvfderiv I ψ y v = fderiv ℝ f (e y) (mvfderiv I e y v) := by
      rw [← heq.mvfderiv_eq (I := I), mvfderiv_comp_apply y hf' he'₁, mvfderiv_eq_fderiv_apply,
        mvfderiv_apply_eq_mfderiv_apply]
    rw [hread]
    exact (fderiv ℝ f (e y)).le_of_opNorm_le
      ((hB _ (ball_subset_closedBall hy)).trans (le_max_right _ _)) _
  choose r hr B hB hloc using hlocal
  let U (x : K) := e ⁻¹' ball (e x) (r x)
  have hU (x : K) : IsOpen (U x) := isOpen_ball.preimage he.continuous
  have hcover : K ⊆ ⋃ x, U x := fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU hcover
  let C := 1 + ∑ x ∈ F, B x
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun x _ ↦ (hB x).le)
  refine ⟨C, hC, fun y hy v ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hF hy)
  have hBC : B x ≤ C := by
    have h := Finset.single_le_sum (f := B) (fun z _ ↦ (hB z).le) hx
    dsimp [C]
    linarith
  exact (hloc x y hxy v).trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))

end JainFirst.StripCompactness
