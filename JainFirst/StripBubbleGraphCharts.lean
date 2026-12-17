module

public import JainFirst.StripBubbleBoundary
public import JainFirst.StripCompactnessMeanValue
import TauCeti.Analysis.RCLike.OperatorNorm

/-!
# Orthogonal charts for the inhomogeneous boundary graph

The explicit normal correction pushes the Hamiltonian graph structure forward
to a smooth almost complex structure on its inverse-function window. On the real
source boundary it is exactly the diagonal structure. Thus the graph boundary
is orthogonal there whenever the original target boundary was adapted.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Hamiltonian graph structure pushed forward by the normal correction. -/
@[expose]
def correctedGraphStructure
    (e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V)))
    (J : ℂ × V → V →L[ℝ] V) (X : ℂ × V → V) (q : WithLp 2 (ℂ × V)) :
    WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V) :=
  fderiv ℝ (normalGraphCorrection X) (e.symm q) ∘L
    TauCeti.Floer.graphStructure J (normalHamiltonianForm X) (e.symm q) ∘L
      fderiv ℝ e.symm q

variable {e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V))}
  {J : ℂ × V → V →L[ℝ] V} {X : ℂ × V → V}

/-- The corrected field is smooth on the actual inverse-function target window. -/
theorem contDiffOn_correctedGraphStructure (hJ : ContDiff ℝ ∞ J)
    (hX : ContDiff ℝ ∞ X) (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (correctedGraphStructure e J X) e.target := by
  have hDX : ContDiff ℝ ∞ (fderiv ℝ (normalGraphCorrection X)) :=
    (contDiff_normalGraphCorrection hX).fderiv_right (by simp)
  have hform : ContDiff ℝ ∞ (normalHamiltonianForm X) := contDiff_const.smulRight hX
  have hg := TauCeti.Floer.contDiffOn_graphStructure (W := univ)
    hJ.contDiffOn hform.contDiffOn
  have hg' : ContDiff ℝ ∞ (TauCeti.Floer.graphStructure J (normalHamiltonianForm X)) := by
    simpa only [preimage_univ, contDiffOn_univ] using hg
  exact (hDX.comp_contDiffOn hei).clm_comp
    ((hg'.comp_contDiffOn hei).clm_comp (hei.fderiv_of_isOpen e.open_target (by simp)))

/-- The corrected graph field still squares to minus the identity on its chart
window. The original square identity is required only on the chart source. -/
theorem correctedGraphStructure_square (he : ⇑e = normalGraphCorrection X)
    (hX : ContDiff ℝ ∞ X) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hJ : ∀ p ∈ e.source, ∀ v, J p.ofLp (J p.ofLp v) = -v)
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) (w : WithLp 2 (ℂ × V)) :
    correctedGraphStructure e J X q (correctedGraphStructure e J X q w) = -w := by
  have hp := e.map_target hq
  have hd := ((contDiff_normalGraphCorrection hX).differentiable (by simp) (e.symm q))
  have hdi := (hei.contDiffAt (e.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hAB := e.fderiv_comp_fderiv_symm hq (he ▸ hd) hdi
  have hBA := e.fderiv_symm_comp_fderiv hq (he ▸ hd) hdi
  rw [he] at hAB hBA
  simp only [correctedGraphStructure, ContinuousLinearMap.comp_apply]
  rw [show fderiv ℝ e.symm q
      (fderiv ℝ (normalGraphCorrection X) (e.symm q)
        (TauCeti.Floer.graphStructure J (normalHamiltonianForm X) (e.symm q)
          (fderiv ℝ e.symm q w))) =
      TauCeti.Floer.graphStructure J (normalHamiltonianForm X) (e.symm q)
        (fderiv ℝ e.symm q w) from DFunLike.congr_fun hBA _]
  rw [TauCeti.Floer.graphStructure_graphStructure (hJ _ hp), map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun hAB w)

/-- At real source points the corrected field is diagonal. The normal
Hamiltonian vector can have arbitrary target direction. -/
theorem correctedGraphStructure_real (he : ⇑e = normalGraphCorrection X)
    (hX : ContDiff ℝ ∞ X) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) (hqr : q.fst.im = 0)
    (w : WithLp 2 (ℂ × V)) :
    correctedGraphStructure e J X q w = WithLp.toLp 2 (I * w.fst, J q.ofLp w.snd) := by
  have hf := e.right_inv hq
  rw [he] at hf
  have hfirst : (e.symm q).fst = q.fst := by
    simpa only [normalGraphCorrection, WithLp.toLp_fst] using congrArg WithLp.fst hf
  have hpr : (e.symm q).fst.im = 0 := by rw [hfirst, hqr]
  have hpq : e.symm q = q := (normalGraphCorrection_eq_self hpr).symm.trans hf
  have hd := hasFDerivAt_normalGraphCorrection (hX.differentiable (by simp) q.ofLp) hqr
  have hdi := (hei.contDiffAt (e.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hAB := e.fderiv_comp_fderiv_symm hq (by simpa only [he, hpq] using hd.differentiableAt)
    hdi
  rw [he, hpq, hd.fderiv] at hAB
  have hinv (v : WithLp 2 (ℂ × V)) :
      fderiv ℝ e.symm q v = (normalGraphShear (X q.ofLp)).symm v := by
    apply (normalGraphShear (X q.ofLp)).injective
    simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] using
      DFunLike.congr_fun hAB v
  simp only [correctedGraphStructure, hpq, hd.fderiv, ContinuousLinearMap.comp_apply, hinv]
  exact normalGraphShear_graphStructure J X q w

/-- The graph of the target boundary subspace over the real source axis. -/
def hamiltonianGraphBoundary (L : Submodule ℝ V) : Submodule ℝ (WithLp 2 (ℂ × V)) :=
  (Complex.imCLM.ker.prod L).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toLinearMap

/-- An adapted target boundary remains orthogonal for the corrected Hamiltonian
graph, with the compatibility condition imposed only over real source points. -/
theorem correctedGraphStructure_boundary_orthogonal
    (he : ⇑e = normalGraphCorrection X) (hX : ContDiff ℝ ∞ X)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) {L : Submodule ℝ V}
    (hJL : ∀ p : WithLp 2 (ℂ × V), p ∈ e.source → p.fst.im = 0 → p.snd ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p.ofLp w⟫_ℝ = 0)
    {q v w : WithLp 2 (ℂ × V)} (hq : q ∈ e.target)
    (hqL : q ∈ hamiltonianGraphBoundary L)
    (hv : v ∈ hamiltonianGraphBoundary L) (hw : w ∈ hamiltonianGraphBoundary L) :
    ⟪v, correctedGraphStructure e J X q w⟫_ℝ = 0 := by
  have hqr : q.fst.im = 0 := hqL.1
  have hf := e.right_inv hq
  rw [he] at hf
  have hfirst : (e.symm q).fst = q.fst := by
    simpa only [normalGraphCorrection, WithLp.toLp_fst] using congrArg WithLp.fst hf
  have hpq : e.symm q = q := (normalGraphCorrection_eq_self (by rw [hfirst, hqr])).symm
    |>.trans hf
  have hqs : q ∈ e.source := hpq ▸ e.map_target hq
  rw [correctedGraphStructure_real he hX hei hq hqr, WithLp.prod_inner_apply]
  change ⟪v.fst, I * w.fst⟫_ℝ + ⟪v.snd, J q.ofLp w.snd⟫_ℝ = 0
  have hv' : v.fst.im = 0 ∧ v.snd ∈ L := hv
  have hw' : w.fst.im = 0 ∧ w.snd ∈ L := hw
  have hq' : q.snd ∈ L := hqL.2
  rw [hJL q hqs hqr hq' _ hv'.2 _ hw'.2, add_zero]
  simp [Complex.inner, hv'.1, hw'.1, mul_re, mul_im]

variable [FiniteDimensional ℝ V]

/-- Uniform boundary mean value in the corrected Hamiltonian graph chart.
The perturbation is unrestricted. The small-energy input is the coordinate
graph energy; comparing it with native strip energy is a separate transport
step. All equation, image, and boundary conditions are stated explicitly. -/
theorem exists_correctedGraph_boundary_meanValue
    (he : ⇑e = normalGraphCorrection X) (hJ : ContDiff ℝ ∞ J)
    (hX : ContDiff ℝ ∞ X) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hJsq : ∀ p ∈ e.source, ∀ v, J p.ofLp (J p.ofLp v) = -v)
    {L : Submodule ℝ V}
    (hJL : ∀ p : WithLp 2 (ℂ × V), p ∈ e.source → p.fst.im = 0 → p.snd ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p.ofLp w⟫_ℝ = 0)
    {Q : Set (WithLp 2 (ℂ × V))} (hQ : IsCompact Q) (hQe : Q ⊆ e.target) :
    ∃ δ > 0, ∀ ⦃u : ℂ → WithLp 2 (ℂ × V)⦄ ⦃x z : ℂ⦄ ⦃r ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x r) →
      ContinuousOn (fun y ↦ fderivWithin ℝ u boundaryHalfPlane y 1)
        (boundaryHalfPlane ∩ closedBall x r) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y I =
          correctedGraphStructure e J X (u y) (fderivWithin ℝ u boundaryHalfPlane y 1)) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ hamiltonianGraphBoundary L) →
      MapsTo u (boundaryHalfPlane ∩ ball x r) Q →
      (∫ y in boundaryHalfPlane ∩ ball x r,
        ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) < δ →
      Real.pi * ρ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤
        16 * ∫ y in boundaryHalfPlane ∩ ball x r,
          ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by
  exact
    exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
    e.open_target ((contDiffOn_correctedGraphStructure hJ hX hei).of_le (by simp)) hQ hQe
    (fun p hp v ↦ correctedGraphStructure_square he hX hei hJsq (hQe hp) v)
    (hamiltonianGraphBoundary L).isClosed_of_finiteDimensional
    (fun p hp v hv w hw ↦
      correctedGraphStructure_boundary_orthogonal he hX hei hJL hp.2 hp.1 hv hw)

end JainFirst.StripCompactness
