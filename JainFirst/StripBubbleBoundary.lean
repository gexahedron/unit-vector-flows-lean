module

public import TauCeti.Geometry.Symplectic.Floer.Graph
public import JainFirst.HigherJetInverseFamily
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# A boundary correction for the Hamiltonian graph

The graph of an inhomogeneous strip has a totally real boundary, but its normal
Hamiltonian term need not be orthogonal to that boundary in the product metric.
Subtracting the imaginary source coordinate times the perturbation fixes every
boundary point. Its derivative there is the graph shear, which removes the
Hamiltonian term from the graph structure. The correction has a smooth local
inverse at every real source point. No tangency assumption on the Hamiltonian
vector field is needed.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The shear subtracting a prescribed normal Hamiltonian vector. -/
def normalGraphShear (v : V) : WithLp 2 (ℂ × V) ≃L[ℝ] WithLp 2 (ℂ × V) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V
  let a : (ℂ × V) →L[ℝ] (ℂ × V) :=
    (fst ℝ ℂ V).prod (snd ℝ ℂ V - (Complex.imCLM.comp (fst ℝ ℂ V)).smulRight v)
  let b : (ℂ × V) →L[ℝ] (ℂ × V) :=
    (fst ℝ ℂ V).prod (snd ℝ ℂ V + (Complex.imCLM.comp (fst ℝ ℂ V)).smulRight v)
  e.trans ((ContinuousLinearEquiv.equivOfInverse a b
    (by intro p; ext <;> simp [a, b])
    (by intro p; ext <;> simp [a, b])).trans e.symm)

/-- A correction fixing the entire real-source boundary pointwise. -/
@[expose]
def normalGraphCorrection (X : ℂ × V → V) (p : WithLp 2 (ℂ × V)) :
    WithLp 2 (ℂ × V) :=
  WithLp.toLp 2 (p.fst, p.snd - p.fst.im • X p.ofLp)

/-- The Hamiltonian one-form `X dt` in complex source coordinates. -/
@[expose]
def normalHamiltonianForm (X : ℂ × V → V) (p : ℂ × V) : ℂ →L[ℝ] V :=
  Complex.imCLM.smulRight (X p)

/-- The normal shear preserves the source coordinate and subtracts its imaginary
component times the Hamiltonian vector from the target coordinate. -/
@[simp]
theorem normalGraphShear_apply (v : V) (p : WithLp 2 (ℂ × V)) :
    normalGraphShear v p = WithLp.toLp 2 (p.fst, p.snd - p.fst.im • v) := by
  rfl

/-- The inverse normal shear adds the imaginary source component times the
Hamiltonian vector to the target coordinate. -/
@[simp]
theorem normalGraphShear_symm_apply (v : V) (p : WithLp 2 (ℂ × V)) :
    (normalGraphShear v).symm p = WithLp.toLp 2 (p.fst, p.snd + p.fst.im • v) := by
  rfl

/-- Normal correction leaves every point over the real source axis fixed. -/
theorem normalGraphCorrection_eq_self {X : ℂ × V → V} {p : WithLp 2 (ℂ × V)}
    (hp : p.fst.im = 0) : normalGraphCorrection X p = p := by
  rw [WithLp.ext_iff]
  simp only [normalGraphCorrection, WithLp.ofLp_toLp, hp, zero_smul, sub_zero]
  change (p.ofLp.1, p.ofLp.2) = p.ofLp
  exact Prod.eta p.ofLp

/-- The normal correction is smooth wherever its Hamiltonian coefficient is smooth. -/
theorem contDiff_normalGraphCorrection {X : ℂ × V → V} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (normalGraphCorrection X) := by
  apply WithLp.contDiff_toLp.comp
  exact (contDiff_fst.comp WithLp.contDiff_ofLp).prodMk
    ((contDiff_snd.comp WithLp.contDiff_ofLp).sub
      ((Complex.imCLM.contDiff.comp (contDiff_fst.comp WithLp.contDiff_ofLp)).smul
        (hX.comp WithLp.contDiff_ofLp)))

/-- At a real source point the correction derivative is exactly the graph shear. -/
theorem hasFDerivAt_normalGraphCorrection {X : ℂ × V → V} {p : WithLp 2 (ℂ × V)}
    (hX : DifferentiableAt ℝ X p.ofLp) (hp : p.fst.im = 0) :
    HasFDerivAt (normalGraphCorrection X)
      (normalGraphShear (X p.ofLp)).toContinuousLinearMap p := by
  have hfst := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).hasFDerivAt (x := p)).fst
  have hsnd := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).hasFDerivAt (x := p)).snd
  have hi := Complex.imCLM.hasFDerivAt.comp p hfst
  have hx := hX.hasFDerivAt.comp p
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).hasFDerivAt
  have hd := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.hasFDerivAt.comp p
    (hfst.prodMk (hsnd.sub (hi.smul hx)))
  apply hd.congr_fderiv
  ext w
  change WithLp.toLp 2 (w.fst,
    w.snd - (p.fst.im • (fderiv ℝ X p.ofLp w.ofLp) + w.fst.im • X p.ofLp)) =
      normalGraphShear (X p.ofLp) w
  simp [hp]

/-- Conjugating the Hamiltonian graph by its normal shear gives the unperturbed
product structure. This algebraic identity has no boundary restriction. -/
theorem normalGraphShear_graphStructure
    (J : ℂ × V → V →L[ℝ] V) (X : ℂ × V → V)
    (p w : WithLp 2 (ℂ × V)) :
    normalGraphShear (X p.ofLp)
        (TauCeti.Floer.graphStructure J (normalHamiltonianForm X) p
          ((normalGraphShear (X p.ofLp)).symm w)) =
      WithLp.toLp 2 (I * w.fst, J p.ofLp w.snd) := by
  simp [TauCeti.Floer.graphStructure_apply, normalHamiltonianForm]

variable [CompleteSpace V]

/-- The boundary-fixing normal correction admits a smooth local inverse at each
real source point. The forward map is the explicit correction on its whole domain. -/
theorem exists_smooth_normalGraphCorrection_inverse
    {X : ℂ × V → V} (hX : ContDiff ℝ ∞ X) {p : WithLp 2 (ℂ × V)}
    (hp : p.fst.im = 0) :
    ∃ e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V)),
      ⇑e = normalGraphCorrection X ∧ p ∈ e.source ∧ p ∈ e.target ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hd := hasFDerivAt_normalGraphCorrection (hX.differentiable (by simp) _) hp
  obtain ⟨e, _, _, _, _, he, hps, _, _, hsi, _, _⟩ :=
    HigherConvergence.exists_smooth_inverse_family
      (l := atTop) (f := fun _ : ℕ ↦ normalGraphCorrection X)
      (f₀ := normalGraphCorrection X) isOpen_univ (mem_univ p)
      (Eventually.of_forall fun _ ↦ (contDiff_normalGraphCorrection hX).contDiffOn)
      (contDiff_normalGraphCorrection hX).contDiffOn
      (fun k _ _ ↦ ((contDiff_normalGraphCorrection hX).of_le
        (show (k : ℕ∞ω) ≤ ∞ by simp)).contDiffAt.tendstoContDiffAt_const)
      ⟨normalGraphShear (X p.ofLp), hd.fderiv.symm⟩
  refine ⟨e, he, hps, ?_, he ▸ (contDiff_normalGraphCorrection hX).contDiffOn, hsi⟩
  simpa only [he, normalGraphCorrection_eq_self hp] using e.map_source hps

end JainFirst.StripCompactness
