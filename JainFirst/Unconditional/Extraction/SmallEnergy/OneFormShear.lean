module

public import JainFirst.StripBubbleGraphCharts
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd

/-!
# Small energy, boundary: the normal shear of the graph for a general one-form

Gromov's graph construction (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., §8.1) turns the
inhomogeneous equation `∂ₜu - B(z, u) i = J(z, u)(∂ₛu - B(z, u) 1)` with a Hamiltonian one-form
`B = ds ⊗ X_s + dt ⊗ X_t` into a holomorphic curve `ũ = (z, u)` for the graph structure
`J̃(z, x)(ζ, v) = (i ζ, J(z, x)(v - B ζ) + B (i ζ))` (`TauCeti.Floer.graphStructure`). The boundary
version of the mean-value inequality (McDuff–Salamon Lemma 4.3.1 (ii), Frauenfelder–Zehmisch
§2.2) needs the boundary `ℝ × L` of the graph to be sent by `J̃` into its orthogonal complement.
At a real source point with `X_s = 0` (zero tangential perturbation on the edge) one has
`J̃(ζ, v) = (i ζ, J v + (re ζ) X_t)`, and the normal component `X_t` spoils this.

The normal shear `S_c (ζ, w) = (ζ, w - (im ζ) c)` with `c = X_t = B(i)` conjugates the graph
structure to `(ζ, w) ↦ (i ζ, J(w - (re ζ) X_s) - (im ζ) X_s)`
(`normalGraphShear_graphStructure_oneForm`), which is diagonal when `X_s = 0`. The shear is the
derivative on the real axis of the boundary-fixing correction
`Φ(z, x) = (z, x - (im z) B(z, x)(i))` (`JainFirst.StripCompactness.normalGraphCorrection`).
Pushing the graph structure forward by a local inverse `e` of `Φ` gives the corrected structure
`e.symm.pullbackEnd (graphStructure J B)`, which is diagonal at real points
(`oneFormCorrected_real`) and hence sends the graph boundary into its orthogonal complement
when `J` does so for `L` (`oneFormCorrected_boundary_orthogonal`). This generalizes
`JainFirst.StripCompactness.correctedGraphStructure`, which treats only the one-form `X dt`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

open JainFirst.StripCompactness

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Conjugating the graph structure of a general one-form by its normal shear.** With
`c = B(i)`, `S_c ∘ J̃ ∘ S_c⁻¹ (ζ, w) = (i ζ, J(w - (re ζ) B(1)) - (im ζ) B(1))`. -/
theorem normalGraphShear_graphStructure_oneForm (J : ℂ × V → V →L[ℝ] V)
    (B : ℂ × V → ℂ →L[ℝ] V) (p w : WithLp 2 (ℂ × V)) :
    normalGraphShear (B p.ofLp I)
        (TauCeti.Floer.graphStructure J B p ((normalGraphShear (B p.ofLp I)).symm w)) =
      WithLp.toLp 2 (I * w.fst, J p.ofLp (w.snd - w.fst.re • B p.ofLp 1) -
        w.fst.im • B p.ofLp 1) := by
  have hB (ζ : ℂ) : B p.ofLp ζ = ζ.re • B p.ofLp 1 + ζ.im • B p.ofLp I := by
    conv_lhs => rw [show ζ = ζ.re • (1 : ℂ) + ζ.im • I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [normalGraphShear_symm_apply, TauCeti.Floer.graphStructure_apply, normalGraphShear_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hB (w.fst), hB (I * w.fst)]
  congr 2
  simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, mul_im]
  rw [show w.snd + w.fst.im • B p.ofLp I - (w.fst.re • B p.ofLp 1 + w.fst.im • B p.ofLp I) =
    w.snd - w.fst.re • B p.ofLp 1 by abel]
  simp only [zero_add, neg_smul]
  abel

/-- At a point where the tangential coefficient `B(1)` vanishes, the conjugated graph structure
is the diagonal structure `(ζ, w) ↦ (i ζ, J w)`. -/
theorem normalGraphShear_graphStructure_oneForm_of_eq_zero (J : ℂ × V → V →L[ℝ] V)
    (B : ℂ × V → ℂ →L[ℝ] V) {p : WithLp 2 (ℂ × V)} (hB : B p.ofLp 1 = 0)
    (w : WithLp 2 (ℂ × V)) :
    normalGraphShear (B p.ofLp I)
        (TauCeti.Floer.graphStructure J B p ((normalGraphShear (B p.ofLp I)).symm w)) =
      WithLp.toLp 2 (I * w.fst, J p.ofLp w.snd) := by
  rw [normalGraphShear_graphStructure_oneForm, hB]
  simp

end Algebra

section Corrected

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V))}
  {J : ℂ × V → V →L[ℝ] V} {B : ℂ × V → ℂ →L[ℝ] V}

/-- A local inverse of the correction fixes the real source points of its target. -/
theorem symm_eq_self_of_im_eq_zero (he : ⇑e = normalGraphCorrection fun r ↦ B r I)
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) (hqr : q.fst.im = 0) : e.symm q = q := by
  have hf := e.right_inv hq
  rw [he] at hf
  have hfirst : (e.symm q).fst = q.fst := by
    simpa only [normalGraphCorrection, WithLp.toLp_fst] using congrArg WithLp.fst hf
  exact (normalGraphCorrection_eq_self (by rw [hfirst, hqr])).symm.trans hf

/-- A local inverse of the correction preserves the source coordinate. -/
theorem symm_fst (he : ⇑e = normalGraphCorrection fun r ↦ B r I)
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) : (e.symm q).fst = q.fst := by
  have hf := e.right_inv hq
  rw [he] at hf
  simpa only [normalGraphCorrection, WithLp.toLp_fst] using congrArg WithLp.fst hf

/-- **The corrected graph structure is diagonal at real source points** where the tangential
coefficient of the one-form vanishes. -/
theorem oneFormCorrected_real (he : ⇑e = normalGraphCorrection fun r ↦ B r I)
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) (hqr : q.fst.im = 0)
    (hX : DifferentiableAt ℝ (fun r : ℂ × V ↦ B r I) q.ofLp)
    (hes : DifferentiableAt ℝ e.symm q) (hB1 : B q.ofLp 1 = 0) (w : WithLp 2 (ℂ × V)) :
    e.symm.pullbackEnd (TauCeti.Floer.graphStructure J B) q w =
      WithLp.toLp 2 (I * w.fst, J q.ofLp w.snd) := by
  have hpq : e.symm q = q := symm_eq_self_of_im_eq_zero he hq hqr
  have hd := hasFDerivAt_normalGraphCorrection hX hqr
  have hed : DifferentiableAt ℝ e q := by
    rw [he]; exact hd.differentiableAt
  have hAB := e.fderiv_comp_fderiv_symm hq (by rwa [hpq]) hes
  rw [hpq, he, hd.fderiv] at hAB
  have hinv (v : WithLp 2 (ℂ × V)) :
      fderiv ℝ e.symm q v = (normalGraphShear (B q.ofLp I)).symm v := by
    apply (normalGraphShear (B q.ofLp I)).injective
    simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe] using
      DFunLike.congr_fun hAB v
  rw [OpenPartialHomeomorph.pullbackEnd_apply, OpenPartialHomeomorph.symm_symm, hpq, hinv, he,
    hd.fderiv]
  exact normalGraphShear_graphStructure_oneForm_of_eq_zero J B hB1 w

end Corrected

section Orthogonal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V))}
  {J : ℂ × V → V →L[ℝ] V} {B : ℂ × V → ℂ →L[ℝ] V}

/-- The graph `ℝ × L` of a target boundary subspace over the real source axis. -/
def graphBoundary (L : Submodule ℝ V) : Submodule ℝ (WithLp 2 (ℂ × V)) :=
  (Complex.imCLM.ker.prod L).comap (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toLinearMap

theorem mem_graphBoundary {L : Submodule ℝ V} {q : WithLp 2 (ℂ × V)} :
    q ∈ graphBoundary L ↔ q.fst.im = 0 ∧ q.snd ∈ L := Iff.rfl

/-- **The corrected graph structure sends the graph boundary into its orthogonal complement**
at real points where `J` does so for `L` and the tangential coefficient `B(1)` vanishes. -/
theorem oneFormCorrected_boundary_orthogonal
    (he : ⇑e = normalGraphCorrection fun r ↦ B r I) {L : Submodule ℝ V}
    {q : WithLp 2 (ℂ × V)} (hq : q ∈ e.target) (hqL : q ∈ graphBoundary L)
    (hX : DifferentiableAt ℝ (fun r : ℂ × V ↦ B r I) q.ofLp)
    (hes : DifferentiableAt ℝ e.symm q) (hB1 : B q.ofLp 1 = 0)
    (hJL : ∀ a ∈ L, ∀ b ∈ L, ⟪a, J q.ofLp b⟫_ℝ = 0)
    {v w : WithLp 2 (ℂ × V)} (hv : v ∈ graphBoundary L)
    (hw : w ∈ graphBoundary L) :
    ⟪v, e.symm.pullbackEnd (TauCeti.Floer.graphStructure J B) q w⟫_ℝ = 0 := by
  rw [oneFormCorrected_real he hq (mem_graphBoundary.1 hqL).1 hX hes hB1,
    WithLp.prod_inner_apply]
  change ⟪v.fst, I * w.fst⟫_ℝ + ⟪v.snd, J q.ofLp w.snd⟫_ℝ = 0
  have hv' : v.fst.im = 0 ∧ v.snd ∈ L := hv
  have hw' : w.fst.im = 0 ∧ w.snd ∈ L := hw
  rw [hJL _ hv'.2 _ hw'.2, add_zero]
  simp [Complex.inner, hv'.1, hw'.1, mul_re, mul_im]

end Orthogonal

end JainFirst.Unconditional.Extraction.SmallEnergy
