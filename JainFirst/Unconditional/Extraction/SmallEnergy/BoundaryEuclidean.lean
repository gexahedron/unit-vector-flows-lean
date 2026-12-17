module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryCorrection
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryMeanValue
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Small energy, boundary: the Euclidean mean-value inequality near an edge point

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii) (the boundary mean-value
inequality, proved by reflecting the energy density, which satisfies the Neumann condition for a
metric adapted to the boundary), applied through Gromov's graph construction (§8.1) to the
inhomogeneous equation `∂ₜu - B(z, u) i = J(z, u)(∂ₛu - B(z, u) 1)` on half-discs with boundary
values in a linear Lagrangian `L`, uniformly along convergent data (Remark 4.3.2); see also
Frauenfelder–Zehmisch, arXiv 1403.6139v2, §2.2.

Hypotheses on the edge: `J(s, x)` sends `L` into `L⊥` for real `s` and `x ∈ L` (the adapted
coordinates of a structure `J₀` along a Lagrangian, `JainFirst.exists_lagrangianBoundaryChart`),
and the tangential coefficient `B(s, x)(1)` of the one-form vanishes for real `s` (zero
tangential perturbation). The graph `ũ = (z, u)` is corrected by the local inverse of
`Φ(z, x) = (z, x - (im z) B(z, x)(i))` from `exists_correctedGraph_window`; the corrected graph
`v = Φ ∘ ũ` is holomorphic for the corrected structure, which is adapted to the boundary `ℝ × L`
(`oneFormCorrected_boundary_orthogonal`), so TauCeti's boundary core
`TauCeti.pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball` applies
to `v`, and the estimate returns to `ũ` through `DΦ` and its inverse:
`π ρ² (1 + ‖∂ₛu(z)‖²) ≤ C ∫_{H ∩ B_r(x)} (1 + ‖∂ₛu‖²)` below an energy threshold
(`exists_local_boundary_meanValue`). The graph energy `1 + ‖∂ₛu‖²` carries the source area.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped ContDiff InnerProductSpace OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

open JainFirst.StripCompactness

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- The `L²` distance on `ℂ × V` is at most twice the product distance. -/
theorem dist_toLp_le_two_mul (a b : ℂ × V) :
    dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ≤ 2 * dist a b := by
  have h1 : ‖a.1 - b.1‖ ≤ dist a b := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have h2 : ‖a.2 - b.2‖ ≤ dist a b := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have hsq : dist (WithLp.toLp 2 a) (WithLp.toLp 2 b) ^ 2 ≤ (2 * dist a b) ^ 2 := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub]
    nlinarith [norm_nonneg (a.1 - b.1), norm_nonneg (a.2 - b.2), dist_nonneg (x := a) (y := b)]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) (by norm_num)).1 hsq

/-- The derivative of the graph map within a set. -/
theorem fderivWithin_graph_apply' {u : ℂ → V} {S : Set ℂ} {z : ℂ}
    (hS : UniqueDiffWithinAt ℝ S z) (hu : DifferentiableWithinAt ℝ u S z) (w : ℂ) :
    fderivWithin ℝ (fun y ↦ WithLp.toLp 2 (y, u y)) S z w =
      WithLp.toLp 2 (w, fderivWithin ℝ u S z w) := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.hasFDerivAt
    |>.comp_hasFDerivWithinAt z ((hasFDerivWithinAt_id z S).prodMk hu.hasFDerivWithinAt)
  exact DFunLike.congr_fun (h.fderivWithin hS) w

omit [NormedSpace ℝ V] in
theorem norm_toLp_one_sq (w : V) :
    ‖(WithLp.toLp 2 ((1 : ℂ), w) : WithLp 2 (ℂ × V))‖ ^ 2 = 1 + ‖w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp

end Helpers

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The boundary mean-value inequality near an edge point, uniformly along convergent data**
(McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2; Frauenfelder–Zehmisch §2.2). Let `J p`,
`B p` be `C²`, `C³` on an open `W ⊆ ℂ × V` and converge there in `C²`, `C³`; on the real axis
let `J p` send `L` into `L⊥` along `L` and let `B p (·)(1)` vanish. At every point `q₀ ∈ W` over
the real axis there are `ε, δ > 0` and `C ≥ 0` such that, for every member near `∞`, every
solution `u` of `∂ₜu - B(z, u) i = J(z, u)(∂ₛu - B(z, u) 1)` on a half-disc `H ∩ B_R(x)` centred
on the axis, `C³` there, with boundary values in `L`, `J(z, u)² = -1`, graph within `ε` of `q₀`,
and graph energy `∫_{H ∩ B_r(x)} (1 + ‖∂ₛu‖²) < δ` for some `r < R`, satisfies
`π ρ² (1 + ‖∂ₛu(z)‖²) ≤ C ∫_{H ∩ B_r(x)} (1 + ‖∂ₛu‖²)` whenever `z ∈ H` and `B_ρ(z) ⊆ B_r(x)`.
Derivatives are taken within the closed upper half-plane `H`. -/
theorem exists_local_boundary_meanValue {L : Submodule ℝ V}
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V} {B : OnePoint ℕ → ℂ × V → ℂ →L[ℝ] V}
    {W : Set (ℂ × V)} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hB : ∀ p, ContDiffOn ℝ 3 (B p) W)
    (hJc : ∀ q ∈ W, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q)
    (hBc : ∀ q ∈ W, TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ B m) (B ∞) atTop q)
    (hJL : ∀ p, ∀ q ∈ W, q.1.im = 0 → q.2 ∈ L → ∀ a ∈ L, ∀ b ∈ L, ⟪a, J p q b⟫_ℝ = 0)
    (hB1 : ∀ p, ∀ q ∈ W, q.1.im = 0 → B p q 1 = 0)
    {q₀ : ℂ × V} (hq₀ : q₀ ∈ W) (hq₀r : q₀.1.im = 0) :
    ∃ ε > 0, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄, x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → r < R →
      ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u ({y : ℂ | 0 ≤ y.im} ∩ ball x R) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R,
        fderivWithin ℝ u {y : ℂ | 0 ≤ y.im} y I - B p (y, u y) I =
          J p (y, u y) (fderivWithin ℝ u {y : ℂ | 0 ≤ y.im} y 1 - B p (y, u y) 1)) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, ∀ v, J p (y, u y) (J p (y, u y) v) = -v) →
      (∀ y ∈ ball x R, y.im = 0 → u y ∈ L) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, dist (y, u y) q₀ < ε) →
      ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r,
        (1 + ‖fderivWithin ℝ u {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) < δ →
      π * ρ ^ 2 * (1 + ‖fderivWithin ℝ u {y : ℂ | 0 ≤ y.im} z 1‖ ^ 2) ≤
        C * ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r,
          (1 + ‖fderivWithin ℝ u {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) := by
  set q₀' : WithLp 2 (ℂ × V) := WithLp.toLp 2 q₀ with hq₀'_def
  obtain ⟨e, T, ε', ρ₀, A, Λ, hT, hε', hρ₀, hA0, hΛ0, hρT, hεW, hev⟩ :=
    exists_correctedGraph_window hW hJ hB hJc hBc (q₀ := q₀')
      (by simpa [q₀'] using hq₀) (by simpa [q₀'] using hq₀r)
  set A' := 4 * A * A + 2 * A ^ 2 + 8 * A ^ 2 * A ^ 2 with hA'_def
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨ε' / 2, half_pos hε', π / (16 * (A' + 1) * (Λ ^ 2 + 1)), by positivity,
    16 * Λ ^ 2 * Λ ^ 2, by positivity, ?_⟩
  filter_upwards [hev] with p hp
  obtain ⟨hpΦ, hpsrc, hpT, hpmaps, hpc, hpsc, hpW, hpG, hpA, hpΛ₁, hpΛ₂⟩ := hp
  intro u x z r R ρ hx hz hρ hrR hzρ hu hcr hsq huL hclose hE
  set H : Set ℂ := {y : ℂ | 0 ≤ y.im} with hH_def
  set G := correctedGraph (e p) (J p) (B p) with hG_def
  have hIpos : 0 ≤ ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2) :=
    setIntegral_nonneg ((isClosed_le continuous_const continuous_im).measurableSet.inter
      measurableSet_ball) fun y _ ↦ by positivity
  rcases hρ.eq_or_lt with rfl | hρpos
  · simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Λ ^ 2 * Λ ^ 2) hIpos
  have hzr : z ∈ ball x r := hzρ (mem_ball_self hρpos)
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_setOfPred_le_im 0
  have hHR : UniqueDiffOn ℝ (H ∩ ball x R) := hHu.inter isOpen_ball
  have hsubr : H ∩ ball x r ⊆ H ∩ ball x R := inter_subset_inter_right _ (ball_subset_ball hrR.le)
  have hcsub : H ∩ closedBall x r ⊆ H ∩ ball x R :=
    inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hHfd (y : ℂ) (hy : y ∈ ball x R) (f : ℂ → WithLp 2 (ℂ × V)) :
      fderivWithin ℝ f (H ∩ ball x R) y = fderivWithin ℝ f H y :=
    fderivWithin_inter (isOpen_ball.mem_nhds hy)
  have hHfd' (y : ℂ) (hy : y ∈ ball x R) :
      fderivWithin ℝ u (H ∩ ball x R) y = fderivWithin ℝ u H y :=
    fderivWithin_inter (isOpen_ball.mem_nhds hy)
  -- The graph and the corrected graph.
  set ũ : ℂ → WithLp 2 (ℂ × V) := fun y ↦ WithLp.toLp 2 (y, u y) with hũ_def
  set v : ℂ → WithLp 2 (ℂ × V) := fun y ↦ e p (ũ y) with hv_def
  have hũ : ContDiffOn ℝ 3 ũ (H ∩ ball x R) :=
    WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk hu)
  have hũε : ∀ y ∈ H ∩ ball x R, ũ y ∈ closedBall q₀' ε' := fun y hy ↦ by
    have h := dist_toLp_le_two_mul (y, u y) q₀
    have h' := hclose y hy
    rw [mem_closedBall]
    linarith
  have hũsrc : ∀ y ∈ H ∩ ball x R, ũ y ∈ (e p).source := fun y hy ↦ hpsrc (hũε y hy)
  have hvT : ∀ y ∈ H ∩ ball x R, v y ∈ ball q₀' ρ₀ := fun y hy ↦ hpmaps (hũε y hy)
  have hv : ContDiffOn ℝ 3 v (H ∩ ball x R) :=
    hpc.comp hũ fun y hy ↦ hũsrc y hy
  have hdu : ∀ y ∈ H ∩ ball x R, DifferentiableWithinAt ℝ u H y := fun y hy ↦
    (differentiableWithinAt_inter (isOpen_ball.mem_nhds hy.2)).1
      ((hu.differentiableOn (by norm_num)) y hy)
  have hDe : ∀ y ∈ H ∩ ball x R, DifferentiableAt ℝ (e p) (ũ y) := fun y hy ↦
    (hpc.contDiffAt ((e p).open_source.mem_nhds (hũsrc y hy))).differentiableAt (by norm_num)
  have hDes : ∀ y ∈ H ∩ ball x R, DifferentiableAt ℝ (e p).symm (v y) := fun y hy ↦
    (hpsc.contDiffAt ((e p).open_target.mem_nhds ((e p).map_source (hũsrc y hy)))).differentiableAt
      (by norm_num)
  have hsymm : ∀ y ∈ H ∩ ball x R, (e p).symm (v y) = ũ y := fun y hy ↦
    (e p).left_inv (hũsrc y hy)
  -- Derivatives.
  have hdũ : ∀ y ∈ H ∩ ball x R, ∀ w, fderivWithin ℝ ũ H y w =
      WithLp.toLp 2 (w, fderivWithin ℝ u H y w) := fun y hy w ↦
    fderivWithin_graph_apply' (hHu y hy.1) (hdu y hy) w
  have hdũd : ∀ y ∈ H ∩ ball x R, DifferentiableWithinAt ℝ ũ H y := fun y hy ↦
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.differentiableAt.comp_differentiableWithinAt
      y (differentiableWithinAt_id.prodMk (hdu y hy))
  have hdv : ∀ y ∈ H ∩ ball x R, fderivWithin ℝ v H y =
      (fderiv ℝ (e p) (ũ y)).comp (fderivWithin ℝ ũ H y) := fun y hy ↦
    fderiv_comp_fderivWithin y (hDe y hy) (hdũd y hy) (hHu y hy.1)
  -- The corrected graph is holomorphic for the corrected structure.
  have hcrv : ∀ y ∈ H ∩ ball x r, fderivWithin ℝ v H y I = G (v y) (fderivWithin ℝ v H y 1) := by
    intro y hy
    have hyR := hsubr hy
    have hgr : fderivWithin ℝ ũ H y I =
        TauCeti.Floer.graphStructure (J p) (B p) (ũ y) (fderivWithin ℝ ũ H y 1) := by
      rw [hdũ y hyR, hdũ y hyR, TauCeti.Floer.graphStructure_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, mul_one, ũ]
      congr 1
      rw [← hcr y hyR]
      abel_nf
    have hinvId : ∀ w, fderiv ℝ (e p).symm (v y) (fderiv ℝ (e p) (ũ y) w) = w :=
      (e p).fderiv_symm_apply_fderiv_apply_of_mem_source (hũsrc y hyR) (hDe y hyR) (hDes y hyR)
    have hGv : ∀ w', G (v y) w' = fderiv ℝ (e p) (ũ y)
        (TauCeti.Floer.graphStructure (J p) (B p) (ũ y) (fderiv ℝ (e p).symm (v y) w')) := by
      intro w'
      rw [hG_def, correctedGraph, OpenPartialHomeomorph.pullbackEnd_apply,
        OpenPartialHomeomorph.symm_symm, hsymm y hyR]
    rw [hdv y hyR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hgr, hGv,
      hinvId]
  have hmeasr : MeasurableSet (H ∩ ball x r) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
  -- Boundary values and the adapted boundary.
  have hvreal : ∀ y ∈ ball x R, y.im = 0 → v y = ũ y := fun y _ hy0 ↦ by
    simp only [hv_def]
    rw [hpΦ]
    exact normalGraphCorrection_eq_self (by simpa [ũ] using hy0)
  have huL' : ∀ y ∈ ball x r, y.im = 0 → v y ∈ graphBoundary L := fun y hy hy0 ↦ by
    rw [hvreal y (ball_subset_ball hrR.le hy) hy0, mem_graphBoundary]
    exact ⟨by simpa [ũ] using hy0, by simpa [ũ] using huL y (ball_subset_ball hrR.le hy) hy0⟩
  have hvTo : ∀ y ∈ H ∩ ball x R, v y ∈ T := fun y hy ↦
    hρT (ball_subset_closedBall (hvT y hy))
  have hJL' : ∀ y ∈ ball x r, y.im = 0 → ∀ᶠ q in 𝓝[(graphBoundary L : Set _)] (v y),
      ∀ a ∈ graphBoundary L, ∀ b ∈ graphBoundary L, ⟪a, G q b⟫_ℝ = 0 := by
    intro y hy hy0
    have hyH : y ∈ H ∩ ball x R := ⟨hy0.ge, ball_subset_ball hrR.le hy⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hT.mem_nhds (hvTo y hyH))]
      with q hqL hqT a ha b hb
    have hqt : q ∈ (e p).target := hpT hqT
    have hqre : q.fst.im = 0 := (mem_graphBoundary.1 hqL).1
    have hqs : (e p).symm q = q := symm_eq_self_of_im_eq_zero hpΦ hqt hqre
    have hqW : q.ofLp ∈ W := by
      have h := hpW ((e p).map_target hqt)
      rwa [hqs] at h
    exact oneFormCorrected_boundary_orthogonal hpΦ hqt hqL
      ((((hB p).contDiffAt (hW.mem_nhds hqW)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num))
      ((hpsc.contDiffAt ((e p).open_target.mem_nhds hqt)).differentiableAt (by norm_num))
      (hB1 p _ hqW hqre) (hJL p _ hqW hqre (mem_graphBoundary.1 hqL).2) ha hb
  have hJ2 : ∀ y ∈ H ∩ ball x r, ContDiffAt ℝ 2 G (v y) := fun y hy ↦
    hpG.contDiffAt (hT.mem_nhds (hvTo y (hsubr hy)))
  have hJsq' : ∀ y ∈ H ∩ ball x r, ∀ w, G (v y) (G (v y) w) = -w := by
    intro y hy w
    have hyR := hsubr hy
    have hvt : v y ∈ (e p).symm.source := by
      rw [OpenPartialHomeomorph.symm_source]; exact (e p).map_source (hũsrc y hyR)
    refine OpenPartialHomeomorph.pullbackEnd_apply_pullbackEnd_apply hvt (hDes y hyR)
      (by rw [OpenPartialHomeomorph.symm_symm, hsymm y hyR]; exact hDe y hyR) ?_ w
    intro w'
    rw [hsymm y hyR]
    exact TauCeti.Floer.graphStructure_graphStructure (by simpa [ũ] using hsq y hyR) w'
  have hvA : ∀ y ∈ H ∩ ball x r, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k G (v y)‖ ≤ A := fun y hy ↦
    hpA (v y) (ball_subset_closedBall (hvT y (hsubr hy)))
  -- Continuity of the derivatives up to the closed half-disc.
  have hv' : ContinuousOn (fun y ↦ fderivWithin ℝ v H y 1) (H ∩ closedBall x r) :=
    (((hv.continuousOn_fderivWithin hHR (by norm_num)).clm_apply continuousOn_const).mono
      hcsub).congr fun y hy ↦ (congrArg (fun d : ℂ →L[ℝ] WithLp 2 (ℂ × V) ↦ d 1)
        (hHfd y (hcsub hy).2 v)).symm
  have hu' : ContinuousOn (fun y ↦ fderivWithin ℝ u H y 1) (H ∩ closedBall x r) :=
    (((hu.continuousOn_fderivWithin hHR (by norm_num)).clm_apply continuousOn_const).mono
      hcsub).congr fun y hy ↦ (congrArg (fun d : ℂ →L[ℝ] V ↦ d 1)
        (hHfd' y (hcsub hy).2)).symm
  have hcomp : IsCompact (H ∩ closedBall x r) :=
    (isCompact_closedBall x r).inter_left (isClosed_le continuous_const continuous_im)
  have hint_v : IntegrableOn (fun y ↦ ‖fderivWithin ℝ v H y 1‖ ^ 2) (H ∩ ball x r) :=
    ((hv'.norm.pow 2).integrableOn_compact hcomp).mono_set
      (inter_subset_inter_right _ ball_subset_closedBall)
  have hint_u : IntegrableOn (fun y ↦ 1 + ‖fderivWithin ℝ u H y 1‖ ^ 2) (H ∩ ball x r) :=
    (((continuousOn_const.add (hu'.norm.pow 2))).integrableOn_compact hcomp).mono_set
      (inter_subset_inter_right _ ball_subset_closedBall)
  -- Comparison of the energy densities.
  have hdvb : ∀ y ∈ H ∩ ball x R,
      ‖fderivWithin ℝ v H y 1‖ ^ 2 ≤ Λ ^ 2 * (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2) := by
    intro y hy
    rw [hdv y hy, ContinuousLinearMap.comp_apply, ← norm_toLp_one_sq, ← hdũ y hy 1, ← mul_pow]
    gcongr
    exact ((fderiv ℝ (e p) (ũ y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hpΛ₁ _ (hũε y hy)) (norm_nonneg _))
  have hIv : ∫ y in H ∩ ball x r, ‖fderivWithin ℝ v H y 1‖ ^ 2 ≤
      Λ ^ 2 * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_v (hint_u.const_mul _) hmeasr fun y hy ↦ hdvb y (hsubr hy)
  have hsmall : 16 * (4 * A * A + 2 * A ^ 2 + 8 * A ^ 2 * A ^ 2) *
      ∫ y in H ∩ ball x r, ‖fderivWithin ℝ v H y 1‖ ^ 2 < π := by
    have hE' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (A' + 1) * (Λ ^ 2 + 1))).1 hE
    have hIv0 : 0 ≤ ∫ y in H ∩ ball x r, ‖fderivWithin ℝ v H y 1‖ ^ 2 :=
      setIntegral_nonneg hmeasr fun _ _ ↦ sq_nonneg _
    rw [← hA'_def]
    calc 16 * A' * ∫ y in H ∩ ball x r, ‖fderivWithin ℝ v H y 1‖ ^ 2
        ≤ 16 * A' * (Λ ^ 2 * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2)) := by
          gcongr
      _ ≤ (∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2)) *
            (16 * (A' + 1) * (Λ ^ 2 + 1)) := by
          nlinarith [mul_nonneg (mul_nonneg hA'0 (sq_nonneg Λ)) hIpos,
            mul_nonneg hA'0 hIpos, mul_nonneg (sq_nonneg Λ) hIpos]
      _ < π := hE'
  have hcore := pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
    (u := v) (J := G) (L := graphBoundary L) (a := A) (b := A) (c := A) hx hz hρ hzρ
    (graphBoundary L).isClosed_of_finiteDimensional (hv.mono hsubr) hv' hcrv huL' hJL' hJ2 hJsq'
    (fun y hy ↦ by simpa using hvA y hy 0 (by norm_num))
    (fun y hy ↦ by simpa [norm_iteratedFDeriv_one] using hvA y hy 1 (by norm_num))
    (fun y hy ↦ hvA y hy 2 le_rfl) hsmall
  -- Back to the graph of `u`.
  have hzH : z ∈ H ∩ ball x R := ⟨hz, ball_subset_ball hrR.le hzr⟩
  have hback : ‖fderivWithin ℝ ũ H z 1‖ ≤ Λ * ‖fderivWithin ℝ v H z 1‖ := by
    have hinv := (e p).fderiv_symm_apply_fderiv_apply_of_mem_source (hũsrc z hzH) (hDe z hzH)
      (hDes z hzH) (fderivWithin ℝ ũ H z 1)
    rw [hdv z hzH, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← hinv]
    exact ((fderiv ℝ (e p).symm (v z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hpΛ₂ _ (ball_subset_closedBall (hvT z hzH)))
        (norm_nonneg _))
  have hũz : ‖fderivWithin ℝ ũ H z 1‖ ^ 2 = 1 + ‖fderivWithin ℝ u H z 1‖ ^ 2 := by
    rw [hdũ z hzH 1, norm_toLp_one_sq]
  have hb2 : ‖fderivWithin ℝ ũ H z 1‖ ^ 2 ≤ Λ ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2 := by
    rw [← mul_pow]; gcongr
  have hπρ : 0 ≤ π * ρ ^ 2 := by positivity
  calc π * ρ ^ 2 * (1 + ‖fderivWithin ℝ u H z 1‖ ^ 2)
      = π * ρ ^ 2 * ‖fderivWithin ℝ ũ H z 1‖ ^ 2 := by rw [hũz]
    _ ≤ π * ρ ^ 2 * (Λ ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 hπρ
    _ = Λ ^ 2 * (π * ρ ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2) := by ring
    _ ≤ Λ ^ 2 * (16 * ∫ y in H ∩ ball x r, ‖fderivWithin ℝ v H y 1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcore (sq_nonneg Λ)
    _ ≤ Λ ^ 2 * (16 * (Λ ^ 2 * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2))) := by
        gcongr
    _ = 16 * Λ ^ 2 * Λ ^ 2 * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ u H y 1‖ ^ 2) := by ring

end Main

end JainFirst.Unconditional.Extraction.SmallEnergy
