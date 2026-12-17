module

public import JainFirst.LagrangianBoundaryFamilyEnergy
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
import TauCeti.Geometry.Symplectic.Floer.Graph
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Boundary mean-value estimates for source-dependent strip data

Gromov's graph construction makes a source-dependent equation autonomous. The real
source axis and the linear Lagrangian form a linear boundary condition for this graph.
Orthogonality is required only over the source axis. In particular the estimate does
not require the almost complex structure to be fixed on an open boundary collar.

The graph contributes a source-area term. This term must be retained when using the
estimate in a concentration argument on an infinite strip.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def graphBoundary (L : Submodule ℝ V) : Submodule ℝ (WithLp 2 (ℂ × V)) :=
  (Complex.imCLM.ker.prod L).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toLinearMap

private theorem mem_graphBoundary (L : Submodule ℝ V) (p : WithLp 2 (ℂ × V)) :
    p ∈ graphBoundary L ↔ p.fst.im = 0 ∧ p.snd ∈ L := Iff.rfl

private theorem fderivWithin_graph_apply {u : ℂ → V} {S : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hu : DifferentiableWithinAt ℝ u S z) (w : ℂ) :
    fderivWithin ℝ (fun y ↦ WithLp.toLp 2 (y, u y)) S z w =
      WithLp.toLp 2 (w, fderivWithin ℝ u S z w) := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.hasFDerivAt
    |>.comp_hasFDerivWithinAt z ((hasFDerivWithinAt_id z S).prodMk hu.hasFDerivWithinAt)
  exact DFunLike.congr_fun (h.fderivWithin hS) w

private theorem graph_orthogonal {J : ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)}
    {L : Submodule ℝ V}
    (hJL : ∀ p ∈ W, p.1.im = 0 → p.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫_ℝ = 0)
    {p : WithLp 2 (ℂ × V)} (hp : p ∈ graphBoundary L)
    (hpW : p.ofLp ∈ W) {v w : WithLp 2 (ℂ × V)}
    (hv : v ∈ graphBoundary L) (hw : w ∈ graphBoundary L) :
    ⟪v, TauCeti.Floer.graphStructure J 0 p w⟫_ℝ = 0 := by
  obtain ⟨hp₀, hpL⟩ := (mem_graphBoundary L p).1 hp
  obtain ⟨hv₀, hvL⟩ := (mem_graphBoundary L v).1 hv
  obtain ⟨hw₀, hwL⟩ := (mem_graphBoundary L w).1 hw
  simp only [TauCeti.Floer.graphStructure_apply, Pi.zero_apply, zero_apply,
    sub_zero, add_zero, WithLp.prod_inner_apply]
  change ⟪v.fst, I * w.fst⟫_ℝ + ⟪v.snd, J p.ofLp w.snd⟫_ℝ = 0
  rw [hJL _ hpW hp₀ hpL _ hvL _ hwL, add_zero]
  simp [Complex.inner, hv₀, hw₀, mul_re, mul_im]

variable [FiniteDimensional ℝ V]

/-- Uniform boundary ε-regularity for an unperturbed source-dependent equation in a
linear adapted chart. Only points with source imaginary part zero enter `hJL`.
The density is the graph density, so its integral includes the source area. -/
theorem exists_boundary_meanValue_of_source_dependent
    {J : ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v)
    (hJL : ∀ p ∈ W, p.1.im = 0 → p.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → r < R → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y I =
          J (y, u y) (fderivWithin ℝ u boundaryHalfPlane y 1)) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ L) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r, y ∈ D ∧ u y ∈ K) →
      (∫ y in boundaryHalfPlane ∩ ball x r,
        (1 + ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2)) < δ →
      Real.pi * ρ ^ 2 * (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) ≤
        16 * ∫ y in boundaryHalfPlane ∩ ball x r,
          (1 + ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) := by
  let Q : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hQ : IsCompact Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2
      (hD.prod hK)
  obtain ⟨δ, hδ, hmean⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
      (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
      (TauCeti.Floer.contDiffOn_graphStructure hJ contDiffOn_const) hQ
      (preimage_mono hDKW)
      (fun p hp v ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq _ hp.1 _ hp.2) v)
      (graphBoundary L).isClosed_of_finiteDimensional
      (fun p hp v hv w hw ↦ graph_orthogonal hJL hp.1 hp.2 hv hw)
  have hhalf : {z : ℂ | 0 ≤ z.im} = boundaryHalfPlane := rfl
  rw [hhalf] at hmean
  refine ⟨δ, hδ, ?_⟩
  intro u x z r R ρ hx hz hρ hrR hballs hu hcr huL huK hE
  let U : ℂ → WithLp 2 (ℂ × V) := fun y ↦ WithLp.toLp 2 (y, u y)
  have huniq : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hbig : UniqueDiffOn ℝ (boundaryHalfPlane ∩ ball x R) := huniq.inter isOpen_ball
  have hsub : boundaryHalfPlane ∩ closedBall x r ⊆ boundaryHalfPlane ∩ ball x R :=
    inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hsub' : boundaryHalfPlane ∩ ball x r ⊆ boundaryHalfPlane ∩ ball x R :=
    (inter_subset_inter_right _ ball_subset_closedBall).trans hsub
  have hd (y : ℂ) (hy : y ∈ boundaryHalfPlane ∩ ball x R) :
      DifferentiableWithinAt ℝ u boundaryHalfPlane y := by
    have h := (hu.differentiableOn (by norm_num)) y hy
    exact (differentiableWithinAt_inter (isOpen_ball.mem_nhds hy.2)).1 h
  have hDU (y : ℂ) (hy : y ∈ boundaryHalfPlane ∩ ball x R) (w : ℂ) :
      fderivWithin ℝ U boundaryHalfPlane y w =
        WithLp.toLp 2 (w, fderivWithin ℝ u boundaryHalfPlane y w) :=
    fderivWithin_graph_apply (huniq y hy.1) (hd y hy) w
  have hnorm (y : ℂ) (hy : y ∈ boundaryHalfPlane ∩ ball x r) :
      ‖fderivWithin ℝ U boundaryHalfPlane y 1‖ ^ 2 =
        1 + ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by
    rw [hDU y (hsub' hy), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hUi : ContinuousOn (fun y ↦ fderivWithin ℝ U boundaryHalfPlane y 1)
      (boundaryHalfPlane ∩ closedBall x r) := by
    have hcont : ContDiffOn ℝ 3 U (boundaryHalfPlane ∩ ball x R) :=
      WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk hu)
    exact (((hcont.continuousOn_fderivWithin hbig (by norm_num)).clm_apply
      (continuousOn_const (c := (1 : ℂ)))).mono hsub).congr fun y hy ↦ by
        exact congrArg (fun d : ℂ →L[ℝ] WithLp 2 (ℂ × V) ↦ d 1)
          (fderivWithin_inter (isOpen_ball.mem_nhds (hsub hy).2)).symm
  have hint : (∫ y in boundaryHalfPlane ∩ ball x r,
      ‖fderivWithin ℝ U boundaryHalfPlane y 1‖ ^ 2) =
      ∫ y in boundaryHalfPlane ∩ ball x r,
        (1 + ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) :=
    setIntegral_congr_fun ((isClosed_le continuous_const continuous_im).measurableSet.inter
      measurableSet_ball) hnorm
  rcases hρ.eq_or_lt with rfl | hρ
  · have hnonneg : 0 ≤ ∫ y in boundaryHalfPlane ∩ ball x r,
        (1 + ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) :=
      setIntegral_nonneg ((isClosed_le continuous_const continuous_im).measurableSet.inter
        measurableSet_ball) fun y _ ↦ by positivity
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hnonneg
  have hU : ContDiffOn ℝ 3 U (boundaryHalfPlane ∩ ball x r) := by
    simpa only [U, Function.comp_def, id_eq] using
      WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk (hu.mono hsub'))
  have h := hmean (u := U) hx hz hρ.le hballs hU hUi
    (fun y hy ↦ by
      change fderivWithin ℝ U boundaryHalfPlane y I =
        TauCeti.Floer.graphStructure J 0 (U y) (fderivWithin ℝ U boundaryHalfPlane y 1)
      rw [hDU y (hsub' hy) I, hDU y (hsub' hy) 1]
      simpa [TauCeti.Floer.graphStructure_apply, U] using
        congrArg (fun v ↦ WithLp.toLp 2 (I, v)) (hcr y hy))
    (fun y hy hy0 ↦ (mem_graphBoundary L _).2 ⟨hy0, huL y hy hy0⟩)
    huK (by rwa [hint])
  have hzS : z ∈ boundaryHalfPlane ∩ ball x r :=
    ⟨hz, hballs (mem_ball_self hρ)⟩
  rwa [hnorm z hzS, hint] at h

end JainFirst.StripCompactness
